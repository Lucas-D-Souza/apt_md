#include <algorithm>
#include <atomic>
#include <cctype>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <dirent.h>
#include <string>
#include <sys/stat.h>
#include <vector>

#include "esp_attr.h"
#include "esp_cpu.h"
#include "esp_heap_caps.h"
#include "esp_log.h"
#include "esp_timer.h"
#include "freertos/FreeRTOS.h"
#include "freertos/queue.h"
#include "freertos/task.h"
#include "lvgl.h"

#include "apt_splash.hpp"
#include "emu_hal.hpp"

extern "C" {
#include "gwenesis.h"

// Variaveis globais exigidas pelo core gwenesis
int system_clock = 0;
int scan_line    = 0;

constexpr int kAudioRawMax = 1200; // Cobre NTSC (888) e PAL (1057) com folga
int16_t gwenesis_sn76489_buffer[kAudioRawMax];
int     sn76489_index = 0;
int     sn76489_clock = 0;

int16_t gwenesis_ym2612_buffer[kAudioRawMax];
int     ym2612_index = 0;
int     ym2612_clock = 0;

// Simbolos internos definidos no gwenesis
extern unsigned char *VRAM;
extern unsigned char  gwenesis_vdp_regs[0x20];
extern unsigned short gwenesis_vdp_status;
extern unsigned short CRAM565[256];
extern int            screen_width;
extern int            screen_height;
extern int            hint_pending;
}

namespace {

constexpr const char *kTag         = "AptMD";
constexpr const char *kRomDir      = "/sdcard/roms/md";
constexpr const char *kSaveDir     = "/sdcard/saves/md";
constexpr uint32_t    kAccentMain  = 0x10B981; // Esmeralda Mega Drive
constexpr uint32_t    kAccentDark  = 0x047857;
constexpr uint32_t    kAccentLight = 0x34D399;

// Downsample 2:1 limpo sobre a taxa nativa 53267 Hz -> 26633 Hz estereo
constexpr uint32_t kAudioRate       = GWENESIS_AUDIO_FREQ_NTSC / 2; // 26633 Hz
constexpr int      kMaxStereoFrames = kAudioRawMax / 2;             // 600 frames

// Geometria Retrato: 384x270 (H40 = 6/5 exato, H32 = 3/2 exato, coordenadas pares p/ CO5300)
constexpr int kPortW       = 384;
constexpr int kPortH       = 270;
constexpr int kPortSliceH  = 18;
constexpr int kPortSlices  = kPortH / kPortSliceH; // 15 fatias
constexpr int kPortX       = 12;                   // 12..396 (par)
constexpr int kPortY       = 46;                   // 46..316 (par)

// Geometria Paisagem (90 graus anti-horario, tela fisica 410x502)
// H40 (320px): 480x360 (1.5x exato em X) | H32 (256px): 448x360 (1.75x exato em X)
constexpr int kLandH         = 360; // ao longo de px fisico (24..384, par)
constexpr int kLandPxStart   = 24;
constexpr int kLand40W       = 480; // 320 * 3 / 2 ao longo de py fisico (10..490, par)
constexpr int kLand40PyStart = 10;
constexpr int kLand40SlicePy = 12;  // 4 grupos de 3 = 8 colunas fonte (par)
constexpr int kLand40Slices  = kLand40W / kLand40SlicePy; // 40 fatias

constexpr int kLand32W       = 448; // 256 * 7 / 4 ao longo de py fisico (26..474, par)
constexpr int kLand32PyStart = 26;
constexpr int kLand32SlicePy = 14;  // 2 grupos de 7 = 8 colunas fonte (par)
constexpr int kLand32Slices  = kLand32W / kLand32SlicePy; // 32 fatias

// Tamanho do buffer DMA: max(384*18, 360*14) = 6912 pixels = 13824 bytes
constexpr int kDmaBufPixels = kPortW * kPortSliceH;

static constexpr uint8_t kMap3to2[3] = {0, 0, 1};
static constexpr uint8_t kMap7to4[7] = {0, 0, 1, 2, 2, 3, 3};

struct RomEntry {
    std::string filename;
    std::string display_name;
    std::string full_path;
};

// Fila assincrona de eventos YM2612 + SN76489 (Core 0 grava -> Core 1 sintetiza)
constexpr int     kMaxAudioEvents = 4096;
constexpr uint8_t kAudEvtYm       = 0;
constexpr uint8_t kAudEvtPsg      = 1;

struct AudioEvent {
    int32_t target;
    uint8_t type;
    uint8_t addr;
    uint8_t val;
    uint8_t pad;
};

struct AudioFrameJob {
    AudioEvent *events    = nullptr;
    int         count     = 0;
    int         end_clock = 0;
    int         vol_pct   = 75;
    bool        active    = true;
};

// Tabelas de mapeamento Y e transposicao em DRAM (evita cache thrashing na PSRAM)
DRAM_ATTR uint8_t  s_ymap_port_224[kPortH] = {};
DRAM_ATTR uint8_t  s_ymap_port_240[kPortH] = {};
DRAM_ATTR uint8_t  s_ymap_land_224[kLandH] = {};
DRAM_ATTR uint8_t  s_ymap_land_240[kLandH] = {};
DRAM_ATTR uint8_t  s_land_cols[8][240]     = {};
DRAM_ATTR uint16_t s_md_pal[2][256]        = {};

// Double-buffer 8-bit em PSRAM (+320 bytes de margem p/ overdraw H32) + DMA em SRAM interna
uint8_t  *s_md_fb_raw[2] = {nullptr, nullptr};
uint8_t  *s_md_fb[2]     = {nullptr, nullptr};
int       s_fb_w[2]      = {320, 320};
int       s_fb_h[2]      = {224, 224};
uint8_t  *s_rom_buf      = nullptr;
size_t    s_rom_size     = 0;
int16_t  *s_audio_buf    = nullptr;
uint16_t *s_dma_buf[2]   = {nullptr, nullptr};
int       s_dma_idx      = 0;
int       s_last_land_w  = 0;

// Estado do emulador
std::vector<RomEntry> s_roms;
std::string           s_cur_rom_base;
std::atomic<int>      s_volume_pct{75};
std::atomic<bool>     s_audio_on{true};
bool                  s_core_powered = false;

std::atomic<bool>     s_running{false};
std::atomic<bool>     s_paused{false};
std::atomic<bool>     s_landscape{false};
std::atomic<bool>     s_emu_is_paused{false};
std::atomic<bool>     s_video_busy{false};
std::atomic<int>      s_blit_idx{-1};
std::atomic<bool>     s_clear_screen_req{false};
std::atomic<bool>     s_exit_game{false};
std::atomic<bool>     s_exit_factory{false};
std::atomic<bool>     s_menu_req{false};
std::atomic<bool>     s_resume_req{false};
std::atomic<bool>     s_reset_req{false};
std::atomic<int>      s_launch_idx{-1};
std::atomic<uint8_t>  s_pad_state{0}; // bit i = enum gwenesis_bus_pad_button (1 = pressionado)

TaskHandle_t          s_emu_task   = nullptr;
TaskHandle_t          s_video_task = nullptr;
TaskHandle_t          s_input_task = nullptr;
TaskHandle_t          s_audio_task = nullptr;

AudioFrameJob         s_aud_jobs[2];
std::atomic<bool>     s_aud_slot_busy[2]{};
std::atomic<bool>     s_audio_async{false};
int                   s_cur_aud_write_slot = 0;
QueueHandle_t         s_aud_queue          = nullptr;
std::atomic<uint64_t> s_aud_c1_cyc{0};
std::atomic<int>      s_aud_c1_frames{0};

// Savestate I/O
FILE *s_savestate_fp     = nullptr;
int   s_savestate_errors = 0;

// Objetos LVGL
lv_obj_t *s_scr_menu       = nullptr;
lv_obj_t *s_scr_play       = nullptr;
lv_obj_t *s_pause_ov       = nullptr;
lv_obj_t *s_lbl_menu_sub   = nullptr;
lv_obj_t *s_lbl_menu_ctrl  = nullptr;
lv_obj_t *s_lbl_menu_pair  = nullptr;
lv_obj_t *s_lbl_vol        = nullptr;
lv_obj_t *s_lbl_pause_ctrl = nullptr;
lv_obj_t *s_lbl_status     = nullptr;

// ============================================================
// UTILITARIOS DE ARQUIVOS E SAVESTATES
// ============================================================
void ensure_dir(const char *path)
{
    struct stat st = {};
    if (stat(path, &st) != 0) mkdir(path, 0777);
}

bool has_md_ext(const std::string &name)
{
    size_t dot = name.find_last_of('.');
    if (dot == std::string::npos) return false;
    std::string ext = name.substr(dot);
    for (char &c : ext) c = static_cast<char>(std::tolower(static_cast<unsigned char>(c)));
    return (ext == ".md" || ext == ".bin" || ext == ".gen" || ext == ".smd");
}

std::string strip_ext(const std::string &name)
{
    size_t pos = name.find_last_of('.');
    return (pos == std::string::npos) ? name : name.substr(0, pos);
}

std::string make_save_path(const char *ext)
{
    return std::string(kSaveDir) + "/" + s_cur_rom_base + ext;
}

bool md_save_state_file(const char *path)
{
    s_savestate_fp = fopen(path, "wb");
    if (!s_savestate_fp) return false;
    s_savestate_errors = 0;
    gwenesis_save_state();
    fclose(s_savestate_fp);
    s_savestate_fp = nullptr;
    return s_savestate_errors == 0;
}

bool md_load_state_file(const char *path)
{
    s_savestate_fp = fopen(path, "rb");
    if (!s_savestate_fp) return false;
    s_savestate_errors = 0;
    gwenesis_load_state();
    fclose(s_savestate_fp);
    s_savestate_fp = nullptr;
    if (s_savestate_errors == 0) {
        YM2612_SyncShadowFromChip();
        return true;
    }
    bool prev_async = s_audio_async.exchange(false, std::memory_order_acq_rel);
    reset_emulation();
    YM2612_SyncShadowFromChip();
    s_audio_async.store(prev_async, std::memory_order_release);
    return false;
}

void scan_roms(void)
{
    s_roms.clear();
    if (!emu_hal::sd_is_mounted()) return;

    ensure_dir("/sdcard/roms");
    ensure_dir(kRomDir);
    ensure_dir("/sdcard/saves");
    ensure_dir(kSaveDir);

    DIR *dir = opendir(kRomDir);
    if (!dir) return;

    struct dirent *ent = nullptr;
    while ((ent = readdir(dir)) != nullptr) {
        if (ent->d_name[0] == '.') continue;
        std::string fname = ent->d_name;
        if (!has_md_ext(fname)) continue;
        RomEntry r;
        r.filename     = fname;
        r.display_name = strip_ext(fname);
        r.full_path    = std::string(kRomDir) + "/" + fname;
        s_roms.push_back(std::move(r));
    }
    closedir(dir);

    std::sort(s_roms.begin(), s_roms.end(), [](const RomEntry &a, const RomEntry &b) {
        return a.display_name < b.display_name;
    });
    ESP_LOGI(kTag, "Encontradas %u ROMs em %s", (unsigned)s_roms.size(), kRomDir);
}

void update_menu_ctrl_labels(void)
{
    bool en   = emu_hal::ext_pad_is_enabled();
    bool conn = emu_hal::ext_pad_is_connected();
    bool pair = emu_hal::ext_pad_is_pairing();

    if (s_lbl_menu_sub) {
        const char *cst = pair ? "Pareando..." : (conn ? "Ctrl OK" : (en ? "Aguard. Ctrl" : "Touch"));
        lv_label_set_text_fmt(s_lbl_menu_sub, "%s  |  Bat: %u%%",
                              cst, (unsigned)emu_hal::get_battery_percent());
    }
    if (s_lbl_menu_ctrl) {
        lv_label_set_text(s_lbl_menu_ctrl, en ? "Ctrl Ext: ON" : "Ctrl Ext: OFF");
    }
    if (s_lbl_menu_pair) {
        lv_label_set_text(s_lbl_menu_pair, pair ? "Pareando..." : "Parear");
    }
}

void update_pause_ctrl_label(void)
{
    if (!s_lbl_pause_ctrl) return;
    const char *st = emu_hal::ext_pad_is_pairing() ? "Pareando..."
                   : (emu_hal::ext_pad_is_connected() ? "OK"
                   : (emu_hal::ext_pad_is_enabled() ? "ON" : "OFF"));
    lv_label_set_text_fmt(s_lbl_pause_ctrl, "Ctrl Ext: %s (Toque p/ Parear)", st);
}

// ============================================================
// PIPELINE DE VIDEO ASSINCRONO NO CORE 1: RETRATO E PAISAGEM
// ============================================================
void init_video_tables(void)
{
    for (int dy = 0; dy < kPortH; dy++) {
        s_ymap_port_224[dy] = static_cast<uint8_t>((dy * 224) / kPortH);
        s_ymap_port_240[dy] = static_cast<uint8_t>((dy * 240) / kPortH);
    }
    for (int dy = 0; dy < kLandH; dy++) {
        s_ymap_land_224[dy] = static_cast<uint8_t>((dy * 224) / kLandH);
        s_ymap_land_240[dy] = static_cast<uint8_t>((dy * 240) / kLandH);
    }
}

inline void IRAM_ATTR expand_line_320_to_384(const uint8_t *src, const uint16_t *pal, uint16_t *dst)
{
    for (int i = 0; i < 320; i += 5) {
        uint16_t p0 = pal[src[i + 0]];
        uint16_t p1 = pal[src[i + 1]];
        uint16_t p2 = pal[src[i + 2]];
        uint16_t p3 = pal[src[i + 3]];
        uint16_t p4 = pal[src[i + 4]];
        dst[0] = p0;
        dst[1] = p1;
        dst[2] = p2;
        dst[3] = p2;
        dst[4] = p3;
        dst[5] = p4;
        dst += 6;
    }
}

inline void IRAM_ATTR expand_line_256_to_384(const uint8_t *src, const uint16_t *pal, uint16_t *dst)
{
    for (int i = 0; i < 256; i += 2) {
        uint16_t p0 = pal[src[i + 0]];
        uint16_t p1 = pal[src[i + 1]];
        dst[0] = p0;
        dst[1] = p0;
        dst[2] = p1;
        dst += 3;
    }
}

void IRAM_ATTR md_blit_portrait(const uint8_t *fb, const uint16_t *pal, int src_w, int src_h)
{
    const uint8_t *ymap = (src_h >= 240) ? s_ymap_port_240 : s_ymap_port_224;
    const bool     h40  = (src_w >= 320);

    for (int slice = 0; slice < kPortSlices; slice++) {
        uint16_t *out = s_dma_buf[s_dma_idx];
        s_dma_idx ^= 1;

        int dy_base = slice * kPortSliceH;
        int prev_sy = -1;
        uint16_t *dst_row = out;

        for (int r = 0; r < kPortSliceH; r++) {
            int sy = ymap[dy_base + r];
            if (sy == prev_sy && r > 0) {
                memcpy(dst_row, dst_row - kPortW, kPortW * sizeof(uint16_t));
            } else {
                const uint8_t *src_row = fb + sy * 320;
                if (h40) expand_line_320_to_384(src_row, pal, dst_row);
                else     expand_line_256_to_384(src_row, pal, dst_row);
                prev_sy = sy;
            }
            dst_row += kPortW;
        }

        int y0 = kPortY + dy_base;
        emu_hal::display_draw_bitmap(kPortX, y0, kPortX + kPortW, y0 + kPortSliceH, out);
    }
}

void IRAM_ATTR md_blit_landscape(const uint8_t *fb, const uint16_t *pal, int src_w, int src_h)
{
    const bool h40 = (src_w >= 320);
    const int  eff_w = h40 ? 320 : 256;
    if (s_last_land_w != eff_w) {
        emu_hal::display_clear_black();
        s_last_land_w = eff_w;
    }

    const uint8_t *ymap    = (src_h >= 240) ? s_ymap_land_240 : s_ymap_land_224;
    const int      land_w  = h40 ? kLand40W       : kLand32W;
    const int      py_base = h40 ? kLand40PyStart : kLand32PyStart;
    const int      slice_h = h40 ? kLand40SlicePy : kLand32SlicePy;
    const int      slices  = h40 ? kLand40Slices  : kLand32Slices;

    for (int slice = 0; slice < slices; slice++) {
        uint16_t *out = s_dma_buf[s_dma_idx];
        s_dma_idx ^= 1;

        int py_off  = slice * slice_h;
        int sx_base = (slices - 1 - slice) * 8;

        // Transpoe 8 colunas 8-bit contiguas da PSRAM para DRAM (1.9 KB)
        const uint8_t *row_ptr = fb + sx_base;
        for (int y = 0; y < src_h; y++) {
            s_land_cols[0][y] = row_ptr[0];
            s_land_cols[1][y] = row_ptr[1];
            s_land_cols[2][y] = row_ptr[2];
            s_land_cols[3][y] = row_ptr[3];
            s_land_cols[4][y] = row_ptr[4];
            s_land_cols[5][y] = row_ptr[5];
            s_land_cols[6][y] = row_ptr[6];
            s_land_cols[7][y] = row_ptr[7];
            row_ptr += 320;
        }

        int prev_sx = -1;
        uint16_t *dst_row = out;

        for (int r = 0; r < slice_h; r++) {
            int lx = (land_w - 1) - (py_off + r);
            int sx = h40 ? ((lx / 3) * 2 + kMap3to2[lx % 3])
                         : ((lx / 7) * 4 + kMap7to4[lx % 7]);

            if (sx == prev_sx && r > 0) {
                memcpy(dst_row, dst_row - kLandH, kLandH * sizeof(uint16_t));
            } else {
                const uint8_t *col = s_land_cols[sx - sx_base];
                for (int px = 0; px < kLandH; px++) {
                    dst_row[px] = pal[col[ymap[px]]];
                }
                prev_sx = sx;
            }
            dst_row += kLandH;
        }

        int py0 = py_base + py_off;
        emu_hal::display_draw_bitmap(kLandPxStart, py0,
                                     kLandPxStart + kLandH, py0 + slice_h, out);
    }
}

void video_task_fn(void *)
{
    while (s_running.load(std::memory_order_acquire)) {
        ulTaskNotifyTake(pdTRUE, pdMS_TO_TICKS(50));
        if (!s_running.load(std::memory_order_acquire)) break;

        if (s_clear_screen_req.load(std::memory_order_acquire)) {
            s_video_busy.store(true, std::memory_order_release);
            emu_hal::display_clear_black();
            s_last_land_w = 0;
            s_video_busy.store(false, std::memory_order_release);
            s_clear_screen_req.store(false, std::memory_order_release);
            continue;
        }

        int idx = s_blit_idx.load(std::memory_order_acquire);
        if (idx < 0 || idx > 1) continue;

        if (s_paused.load(std::memory_order_acquire)) {
            s_blit_idx.store(-1, std::memory_order_release);
            continue;
        }

        s_video_busy.store(true, std::memory_order_release);
        if (s_md_fb[idx] && s_dma_buf[0] && s_dma_buf[1]) {
            if (s_landscape.load(std::memory_order_relaxed)) {
                md_blit_landscape(s_md_fb[idx], s_md_pal[idx], s_fb_w[idx], s_fb_h[idx]);
            } else {
                md_blit_portrait(s_md_fb[idx], s_md_pal[idx], s_fb_w[idx], s_fb_h[idx]);
            }
        }
        s_video_busy.store(false, std::memory_order_release);
        s_blit_idx.store(-1, std::memory_order_release);
    }

    s_clear_screen_req.store(false, std::memory_order_release);
    s_video_busy.store(false, std::memory_order_release);
    s_blit_idx.store(-1, std::memory_order_release);
    emu_hal::display_wait_flush();
    s_video_task = nullptr;
    vTaskDelete(nullptr);
}

// ============================================================
// SINCRONIZACAO DE PAUSA E ORIENTACAO (CORE 0 <-> CORE 1)
// ============================================================
void pause_emu_sync(void)
{
    s_paused.store(true, std::memory_order_release);
    if (s_emu_task) {
        int waited = 0;
        while (!s_emu_is_paused.load(std::memory_order_acquire) && waited < 600) {
            vTaskDelay(pdMS_TO_TICKS(5));
            waited += 5;
        }
        if (waited >= 600) {
            ESP_LOGW(kTag, "Timeout aguardando emu_task pausar");
        }
    }
    if (s_audio_task) {
        int waited = 0;
        while ((s_aud_slot_busy[0].load(std::memory_order_acquire) ||
                s_aud_slot_busy[1].load(std::memory_order_acquire)) && waited < 400) {
            vTaskDelay(pdMS_TO_TICKS(5));
            waited += 5;
        }
    }
    if (s_video_task) {
        int waited = 0;
        while ((s_video_busy.load(std::memory_order_acquire) ||
                s_blit_idx.load(std::memory_order_acquire) >= 0) && waited < 400) {
            vTaskDelay(pdMS_TO_TICKS(5));
            waited += 5;
        }
    }
    emu_hal::display_wait_flush();
}

void apply_orientation_surface(bool landscape, bool lvgl_already_paused)
{
    s_landscape.store(landscape, std::memory_order_relaxed);
    if (landscape) {
        if (!lvgl_already_paused) {
            emu_hal::display_pause_lvgl(true);
        }
        if (s_video_task) {
            s_clear_screen_req.store(true, std::memory_order_release);
            xTaskNotifyGive(s_video_task);
            int waited = 0;
            while (s_clear_screen_req.load(std::memory_order_acquire) && waited < 400) {
                vTaskDelay(pdMS_TO_TICKS(5));
                waited += 5;
            }
        }
    } else {
        if (lvgl_already_paused) {
            emu_hal::display_pause_lvgl(false);
        }
        if (emu_hal::display_lock(300)) {
            if (s_pause_ov) lv_obj_add_flag(s_pause_ov, LV_OBJ_FLAG_HIDDEN);
            if (s_scr_play) lv_obj_invalidate(s_scr_play);
            emu_hal::display_unlock();
        }
        vTaskDelay(pdMS_TO_TICKS(35));
        emu_hal::display_pause_lvgl(true);
    }
}

void set_pause_status(const char *msg)
{
    if (s_lbl_status) lv_label_set_text(s_lbl_status, msg);
}

void resume_game_from_pause(void)
{
    if (!emu_hal::display_lock(300)) return;
    if (s_pause_ov) lv_obj_add_flag(s_pause_ov, LV_OBJ_FLAG_HIDDEN);
    emu_hal::display_unlock();

    apply_orientation_surface(emu_hal::ext_pad_is_connected(), false);
    emu_hal::ext_pad_set_status("MD", false);
    s_paused.store(false, std::memory_order_release);
}

void open_pause_menu(void)
{
    pause_emu_sync();
    emu_hal::ext_pad_set_status("MD", true);

    emu_hal::display_pause_lvgl(false);
    if (emu_hal::display_lock(300)) {
        if (s_lbl_vol) {
            int v = s_volume_pct.load();
            lv_label_set_text_fmt(s_lbl_vol, "Volume: %d%%", v);
        }
        update_pause_ctrl_label();
        set_pause_status("Jogo pausado");
        if (s_pause_ov) lv_obj_remove_flag(s_pause_ov, LV_OBJ_FLAG_HIDDEN);
        if (s_scr_play) lv_obj_invalidate(s_scr_play);
        emu_hal::display_unlock();
    }
}

// ============================================================
// TASKS: TOUCH/ESP-NOW (CORE 0), AUDIO (CORE 1) E EMULACAO (CORE 0)
// ============================================================
void input_poll_task_fn(void *)
{
    EmuTouchPoint pts[5];
    bool prev_menu     = false;
    bool prev_ext_menu = false;

    while (s_running.load(std::memory_order_relaxed)) {
        if (emu_hal::poll_menu_hw_button()) {
            s_menu_req.store(true);
        }

        uint16_t ext = emu_hal::ext_pad_get_buttons();
        bool ext_menu = (ext & APT_BTN_MENU) != 0;
        if (ext_menu && !prev_ext_menu) {
            s_menu_req.store(true);
        }
        prev_ext_menu = ext_menu;

        if (s_paused.load(std::memory_order_relaxed)) {
            s_pad_state.store(0);
            prev_menu = false;
            vTaskDelay(pdMS_TO_TICKS(25));
            continue;
        }

        // Mapeamento canonico apt_ctrl_proto.h -> Mega Drive 3-btn
        uint8_t mask = 0;
        if (ext & APT_BTN_UP)    mask |= (1U << PAD_UP);
        if (ext & APT_BTN_DOWN)  mask |= (1U << PAD_DOWN);
        if (ext & APT_BTN_LEFT)  mask |= (1U << PAD_LEFT);
        if (ext & APT_BTN_RIGHT) mask |= (1U << PAD_RIGHT);
        if (ext & APT_BTN_Y)     mask |= (1U << PAD_A); // Oeste  -> MD A
        if (ext & APT_BTN_B)     mask |= (1U << PAD_B); // Sul    -> MD B
        if (ext & APT_BTN_A)     mask |= (1U << PAD_C); // Leste  -> MD C
        if (ext & APT_BTN_START) mask |= (1U << PAD_S); // Start  -> MD Start

        bool menu_hit = false;

        if (!s_landscape.load(std::memory_order_relaxed)) {
            uint8_t n = emu_hal::touch_read_multi(pts, 5);
            for (uint8_t i = 0; i < n; i++) {
                int tx = pts[i].x;
                int ty = pts[i].y;

                // Barra superior (y < 44): MENU (esq-centro) e START (dir-centro)
                if (ty < 44) {
                    if (tx >= 86 && tx <= 198)       menu_hit = true;
                    else if (tx >= 212 && tx <= 324) mask |= (1U << PAD_S);
                    continue;
                }

                // Zona inferior (y >= 322): D-Pad a esquerda, arco A / B / C a direita
                if (ty >= 322) {
                    if (tx < 185) {
                        int dx = tx - 92;
                        int dy = ty - 414;
                        if (dx < -18)      mask |= (1U << PAD_LEFT);
                        else if (dx > 18)  mask |= (1U << PAD_RIGHT);
                        if (dy < -18)      mask |= (1U << PAD_UP);
                        else if (dy > 18)  mask |= (1U << PAD_DOWN);
                    } else {
                        auto near = [&](int cx, int cy, int r2) {
                            int dx = tx - cx;
                            int dy = ty - cy;
                            return (dx * dx + dy * dy) <= r2;
                        };
                        constexpr int kHitR2 = 36 * 36;
                        if (near(224, 434, kHitR2)) mask |= (1U << PAD_A);
                        if (near(292, 412, kHitR2)) mask |= (1U << PAD_B);
                        if (near(358, 386, kHitR2)) mask |= (1U << PAD_C);
                    }
                }
            }
        }

        if (menu_hit && !prev_menu) {
            s_menu_req.store(true);
        }
        prev_menu = menu_hit;
        s_pad_state.store(mask, std::memory_order_relaxed);
        vTaskDelay(pdMS_TO_TICKS(s_landscape.load(std::memory_order_relaxed) ? 16 : 12));
    }

    s_pad_state.store(0);
    s_input_task = nullptr;
    vTaskDelete(nullptr);
}

inline int16_t IRAM_ATTR apply_soft_gain(int32_t sample, int32_t gain_q8)
{
    int32_t s = (sample * gain_q8) >> 8;
    constexpr int32_t kKnee = 22000;
    constexpr int32_t kHead = 32767 - kKnee; // 10767

    if (s > kKnee) {
        int32_t e = s - kKnee;
        s = kKnee + (e * kHead) / (e + kHead);
    } else if (s < -kKnee) {
        int32_t e = -s - kKnee;
        s = -(kKnee + (e * kHead) / (e + kHead));
    }
    return static_cast<int16_t>(s);
}

void audio_task_fn(void *)
{
    int slot = 0;
    while (s_running.load(std::memory_order_acquire)) {
        if (xQueueReceive(s_aud_queue, &slot, pdMS_TO_TICKS(50)) != pdTRUE) {
            continue;
        }
        if (slot < 0 || slot > 1) continue;

        AudioFrameJob &job = s_aud_jobs[slot];
        uint32_t c0 = esp_cpu_get_cycle_count();

        const bool aud_active = job.active;
        const int  end_clk    = job.end_clock;
        const int  n_ev       = job.count;

        ym2612_clock  = aud_active ? 0 : 0x1000000;
        ym2612_index  = 0;
        sn76489_clock = aud_active ? 0 : 0x1000000;
        sn76489_index = 0;

        for (int i = 0; i < n_ev; i++) {
            const AudioEvent &ev = job.events[i];
            int t = ev.target;
            if (t < 0) t = 0;
            else if (t > end_clk) t = end_clk;

            if (ev.type == kAudEvtYm) {
                if (aud_active && (ev.addr & 1U) && t > ym2612_clock) ym2612_run(t);
                YM2612Write_Direct(ev.addr, ev.val, t);
            } else {
                if (aud_active && t > sn76489_clock) gwenesis_SN76489_run(t);
                gwenesis_SN76489_Write_Direct(ev.val, t);
            }

        }

        if (aud_active) {
            ym2612_run(end_clk);
            gwenesis_SN76489_run(end_clk);
        }

        uint32_t c1 = esp_cpu_get_cycle_count();
        s_aud_c1_cyc.fetch_add(static_cast<uint32_t>(c1 - c0), std::memory_order_relaxed);
        s_aud_c1_frames.fetch_add(1, std::memory_order_relaxed);

        if (aud_active && s_audio_buf) {
            int n_ym  = std::min(ym2612_index,  kAudioRawMax);
            int n_psg = std::min(sn76489_index, kAudioRawMax);
            int n_raw = std::max(n_ym, n_psg);
            if (n_ym < n_raw)  memset(gwenesis_ym2612_buffer  + n_ym,  0, (n_raw - n_ym)  * sizeof(int16_t));
            if (n_psg < n_raw) memset(gwenesis_sn76489_buffer + n_psg, 0, (n_raw - n_psg) * sizeof(int16_t));

            const int out_frames = std::min(n_raw, kMaxStereoFrames);
            const int32_t gain_q8 = (job.vol_pct * 3 * 256) / 100; // 100% = 3.0x c/ soft-clipper

            for (int f = 0; f < out_frames; f++) {
                int32_t fm  = static_cast<int32_t>(gwenesis_ym2612_buffer[f]);
                int32_t psg = static_cast<int32_t>(gwenesis_sn76489_buffer[f]);
                int32_t mix = fm + (psg >> 1); // PSG a -6dB relativo ao FM (ja em 26633 Hz)
                int16_t s   = apply_soft_gain(mix, gain_q8);
                s_audio_buf[f * 2 + 0] = s;
                s_audio_buf[f * 2 + 1] = s;
            }

            if (out_frames > 0) {
                emu_hal::audio_write(s_audio_buf,
                                     static_cast<size_t>(out_frames) * 2 * sizeof(int16_t),
                                     25);
            }
        }

        s_aud_slot_busy[slot].store(false, std::memory_order_release);
    }

    s_aud_slot_busy[0].store(false, std::memory_order_release);
    s_aud_slot_busy[1].store(false, std::memory_order_release);
    s_audio_task = nullptr;
    vTaskDelete(nullptr);
}

void emu_task_fn(void *)
{
    int      write_idx         = 0;
    int      aud_slot          = 0;
    int64_t  next_frame_us     = esp_timer_get_time();
    int64_t  stat_start_us     = next_frame_us;
    int64_t  stat_skip_us      = 0;
    int64_t  stat_draw_us      = 0;
    int      stat_skip_frames  = 0;
    int      stat_drawn_frames = 0;
    int      consecutive_skips = 0;
    uint32_t yield_ctr         = 0;
    uint64_t cyc_m68k          = 0;
    uint64_t cyc_z80           = 0;
    uint64_t cyc_vdp           = 0;

    while (s_running.load(std::memory_order_acquire)) {
        if (s_paused.load(std::memory_order_acquire)) {
            s_emu_is_paused.store(true, std::memory_order_release);
            vTaskDelay(pdMS_TO_TICKS(15));
            next_frame_us = esp_timer_get_time();
            stat_start_us = next_frame_us;
            stat_skip_us = stat_draw_us = 0;
            stat_skip_frames = stat_drawn_frames = 0;
            cyc_m68k = cyc_z80 = cyc_vdp = 0;
            s_aud_c1_cyc.store(0, std::memory_order_relaxed);
            s_aud_c1_frames.store(0, std::memory_order_relaxed);
            continue;
        }
        s_emu_is_paused.store(false, std::memory_order_release);

        if (s_reset_req.exchange(false, std::memory_order_acq_rel)) {
            while (s_aud_slot_busy[0].load(std::memory_order_acquire) ||
                   s_aud_slot_busy[1].load(std::memory_order_acquire)) {
                vTaskDelay(1);
            }
            s_audio_async.store(false, std::memory_order_release);
            reset_emulation();
            YM2612_SyncShadowFromChip();
            s_audio_async.store(true, std::memory_order_release);
            next_frame_us = esp_timer_get_time();
        }

        // Garante que o slot de eventos de audio esteja livre antes de gravar o proximo frame
        while (s_aud_slot_busy[aud_slot].load(std::memory_order_acquire) &&
               s_running.load(std::memory_order_acquire) &&
               !s_paused.load(std::memory_order_acquire)) {
            vTaskDelay(1);
        }
        if (!s_running.load(std::memory_order_acquire) || s_paused.load(std::memory_order_acquire)) {
            continue;
        }
        s_aud_jobs[aud_slot].count = 0;
        s_cur_aud_write_slot       = aud_slot;

        // Atualiza estado do pad antes do frame
        gwenesis_io_get_buttons();

        // 1. Frameskip dinamico
        int64_t t0 = esp_timer_get_time();
        bool video_ready = (s_blit_idx.load(std::memory_order_acquire) < 0);
        bool behind      = (t0 > next_frame_us + 2500);
        bool draw_frame  = video_ready && (!behind || consecutive_skips >= 3);

        if (draw_frame) consecutive_skips = 0;
        else            consecutive_skips++;

        // 2. Executa 1 frame do Mega Drive (M68K + Z80 + VDP; audio gravado p/ Core 1)
        const bool pal             = (REG1_PAL != 0);
        const int  lines_per_frame = pal ? LINES_PER_FRAME_PAL : LINES_PER_FRAME_NTSC;
        const int64_t frame_us     = pal ? 20000LL : 16667LL;
        int hint_counter           = gwenesis_vdp_regs[10];

        screen_width  = REG12_MODE_H40 ? 320 : 256;
        screen_height = pal ? 240 : 224;

        gwenesis_vdp_set_buffer(reinterpret_cast<unsigned short *>(s_md_fb[write_idx]));
        gwenesis_vdp_render_config();

        const bool aud_active = s_audio_on.load(std::memory_order_relaxed) &&
                                (s_volume_pct.load(std::memory_order_relaxed) > 0);

        system_clock = 0;
        zclk         = 0;
        scan_line    = 0;

        while (scan_line < lines_per_frame) {
            uint32_t c0 = esp_cpu_get_cycle_count();
            m68k_run(system_clock + VDP_CYCLES_PER_LINE);
            uint32_t c1 = esp_cpu_get_cycle_count();
            z80_run(system_clock + VDP_CYCLES_PER_LINE);
            uint32_t c2 = esp_cpu_get_cycle_count();

            if (draw_frame && scan_line < screen_height) {
                gwenesis_vdp_render_line(scan_line);
            }
            uint32_t c3 = esp_cpu_get_cycle_count();

            cyc_m68k += static_cast<uint32_t>(c1 - c0);
            cyc_z80  += static_cast<uint32_t>(c2 - c1);
            cyc_vdp  += static_cast<uint32_t>(c3 - c2);

            if ((scan_line == 0) || (scan_line > screen_height)) {
                hint_counter = REG10_LINE_COUNTER;
            }

            if (--hint_counter < 0) {
                if ((REG0_LINE_INTERRUPT != 0) && (scan_line <= screen_height)) {
                    hint_pending = 1;
                    if ((gwenesis_vdp_status & STATUS_VIRQPENDING) == 0) {
                        m68k_update_irq(4);
                    }
                }
                hint_counter = REG10_LINE_COUNTER;
            }

            scan_line++;

            if (scan_line == screen_height) {
                if (REG1_VBLANK_INTERRUPT != 0) {
                    gwenesis_vdp_status |= STATUS_VIRQPENDING;
                    m68k_set_irq(6);
                }
                z80_irq_line(1);
            }
            if (scan_line == (screen_height + 1)) {
                z80_irq_line(0);
            }

            system_clock += VDP_CYCLES_PER_LINE;
        }

        m68k.cycles -= system_clock;
        YM2612_ShadowEndFrame(system_clock);
        int64_t t1 = esp_timer_get_time();

        // 3. Snapshot da paleta (BE) + entrega framebuffer p/ Core 1
        if (draw_frame && s_video_task) {
            uint16_t *pal_dst = s_md_pal[write_idx];
            for (int i = 0; i < 256; i++) {
                pal_dst[i] = __builtin_bswap16(CRAM565[i]);
            }
            s_fb_w[write_idx] = screen_width;
            s_fb_h[write_idx] = screen_height;
            s_blit_idx.store(write_idx, std::memory_order_release);
            xTaskNotifyGive(s_video_task);
            write_idx ^= 1;
            stat_draw_us += (t1 - t0);
            stat_drawn_frames++;
        } else {
            stat_skip_us += (t1 - t0);
            stat_skip_frames++;
        }

        // 4. Despacha eventos YM2612 + SN76489 para a task de audio no Core 1
        s_aud_jobs[aud_slot].end_clock = system_clock;
        s_aud_jobs[aud_slot].active    = aud_active;
        s_aud_jobs[aud_slot].vol_pct   = s_volume_pct.load(std::memory_order_relaxed);
        s_aud_slot_busy[aud_slot].store(true, std::memory_order_release);
        if (xQueueSend(s_aud_queue, &aud_slot, pdMS_TO_TICKS(50)) != pdTRUE) {
            s_aud_slot_busy[aud_slot].store(false, std::memory_order_release);
        } else {
            aud_slot ^= 1;
        }
        int64_t t2 = esp_timer_get_time();

        int total_frames = stat_skip_frames + stat_drawn_frames;
        if (t2 - stat_start_us >= 3000000LL) {
            int64_t elapsed_ms = (t2 - stat_start_us) / 1000;
            if (elapsed_ms > 0 && total_frames > 0) {
                double   skip_ms = stat_skip_frames  ? static_cast<double>(stat_skip_us) / (stat_skip_frames * 1000.0)  : 0.0;
                double   draw_ms = stat_drawn_frames ? static_cast<double>(stat_draw_us) / (stat_drawn_frames * 1000.0) : 0.0;
                double   m68k_ms = static_cast<double>(cyc_m68k) / (total_frames * 240000.0);
                double   z80_ms  = static_cast<double>(cyc_z80)  / (total_frames * 240000.0);
                double   vdp_ms  = stat_drawn_frames ? static_cast<double>(cyc_vdp) / (stat_drawn_frames * 240000.0) : 0.0;
                uint64_t c1_cyc  = s_aud_c1_cyc.exchange(0, std::memory_order_relaxed);
                int      c1_fr   = s_aud_c1_frames.exchange(0, std::memory_order_relaxed);
                double   c1_ms   = c1_fr ? static_cast<double>(c1_cyc) / (c1_fr * 240000.0) : 0.0;

                ESP_LOGI(kTag, "Perf: sim=%d draw=%d fps | 68k=%.1f z80=%.1f vdp=%.1f c1aud=%.1f | skip=%.1f draw=%.1f ms (land=%d)",
                         static_cast<int>((total_frames * 1000LL) / elapsed_ms),
                         static_cast<int>((stat_drawn_frames * 1000LL) / elapsed_ms),
                         m68k_ms, z80_ms, vdp_ms, c1_ms,
                         skip_ms, draw_ms,
                         s_landscape.load() ? 1 : 0);
            }
            stat_start_us = t2;
            stat_skip_us = stat_draw_us = 0;
            stat_skip_frames = stat_drawn_frames = 0;
            cyc_m68k = cyc_z80 = cyc_vdp = 0;
        }

        // 5. Pacing + yield garantido p/ IDLE0 / ESP-NOW
        next_frame_us += frame_us;
        int64_t rem_us = next_frame_us - t2;
        if (rem_us > 1500) {
            vTaskDelay(pdMS_TO_TICKS(static_cast<uint32_t>(rem_us / 1000)));
            yield_ctr = 0;
        } else {
            if (rem_us < -frame_us * 4) {
                next_frame_us = t2;
            }
            if (s_menu_req.load(std::memory_order_relaxed) || (++yield_ctr & 1U) == 0) {
                vTaskDelay(1);
            }
        }
    }

    s_emu_is_paused.store(true, std::memory_order_release);
    s_emu_task = nullptr;
    vTaskDelete(nullptr);
}

// ============================================================
// UI LVGL: TELA DE ROMS + TELA DE JOGO + MENU DE PAUSA
// ============================================================
void make_pill_visual(lv_obj_t *parent, int x, int y, int w, int h, const char *txt, uint32_t col)
{
    lv_obj_t *box = lv_obj_create(parent);
    lv_obj_set_pos(box, x, y);
    lv_obj_set_size(box, w, h);
    lv_obj_set_style_radius(box, h / 2, 0);
    lv_obj_set_style_bg_color(box, lv_color_hex(col), 0);
    lv_obj_set_style_border_color(box, lv_color_hex(0x475569), 0);
    lv_obj_set_style_border_width(box, 1, 0);
    lv_obj_set_style_pad_all(box, 0, 0);
    lv_obj_clear_flag(box, static_cast<lv_obj_flag_t>(LV_OBJ_FLAG_SCROLLABLE | LV_OBJ_FLAG_CLICKABLE));

    lv_obj_t *l = lv_label_create(box);
    lv_label_set_text(l, txt);
    lv_obj_set_style_text_font(l, &lv_font_montserrat_14, 0);
    lv_obj_set_style_text_color(l, lv_color_white(), 0);
    lv_obj_center(l);
}

void make_round_visual(lv_obj_t *parent, int cx, int cy, int diam, const char *txt, uint32_t col, uint32_t border)
{
    lv_obj_t *btn = lv_obj_create(parent);
    lv_obj_set_pos(btn, cx - diam / 2, cy - diam / 2);
    lv_obj_set_size(btn, diam, diam);
    lv_obj_set_style_radius(btn, LV_RADIUS_CIRCLE, 0);
    lv_obj_set_style_bg_color(btn, lv_color_hex(col), 0);
    lv_obj_set_style_border_color(btn, lv_color_hex(border), 0);
    lv_obj_set_style_border_width(btn, 2, 0);
    lv_obj_set_style_pad_all(btn, 0, 0);
    lv_obj_clear_flag(btn, static_cast<lv_obj_flag_t>(LV_OBJ_FLAG_SCROLLABLE | LV_OBJ_FLAG_CLICKABLE));

    lv_obj_t *l = lv_label_create(btn);
    lv_label_set_text(l, txt);
    lv_obj_set_style_text_font(l, &lv_font_montserrat_20, 0);
    lv_obj_set_style_text_color(l, lv_color_white(), 0);
    lv_obj_center(l);
}

void build_menu_screen(void)
{
    if (!emu_hal::display_lock(500)) return;

    lv_obj_t *old = s_scr_menu;
    s_scr_menu = lv_obj_create(nullptr);
    lv_obj_set_style_bg_color(s_scr_menu, lv_color_black(), 0);
    lv_obj_clear_flag(s_scr_menu, LV_OBJ_FLAG_SCROLLABLE);

    lv_obj_t *hdr = lv_label_create(s_scr_menu);
    lv_label_set_text(hdr, "Mega Drive Emu");
    lv_obj_set_style_text_font(hdr, &lv_font_montserrat_20, 0);
    lv_obj_set_style_text_color(hdr, lv_color_hex(kAccentMain), 0);
    lv_obj_align(hdr, LV_ALIGN_TOP_MID, 0, 12);

    s_lbl_menu_sub = lv_label_create(s_scr_menu);
    lv_obj_set_style_text_font(s_lbl_menu_sub, &lv_font_montserrat_14, 0);
    lv_obj_set_style_text_color(s_lbl_menu_sub, lv_color_hex(0x94A3B8), 0);
    lv_obj_align(s_lbl_menu_sub, LV_ALIGN_TOP_MID, 0, 38);

    lv_obj_t *b_ctrl = lv_button_create(s_scr_menu);
    lv_obj_set_pos(b_ctrl, 24, 62);
    lv_obj_set_size(b_ctrl, 186, 36);
    lv_obj_set_style_radius(b_ctrl, 10, 0);
    lv_obj_set_style_bg_color(b_ctrl, lv_color_hex(0x1E293B), 0);
    lv_obj_set_style_shadow_width(b_ctrl, 0, 0);
    lv_obj_add_event_cb(b_ctrl, [](lv_event_t *) {
        emu_hal::haptic_click();
        emu_hal::ext_pad_set_enabled(!emu_hal::ext_pad_is_enabled());
        update_menu_ctrl_labels();
    }, LV_EVENT_CLICKED, nullptr);
    s_lbl_menu_ctrl = lv_label_create(b_ctrl);
    lv_obj_set_style_text_font(s_lbl_menu_ctrl, &lv_font_montserrat_14, 0);
    lv_obj_center(s_lbl_menu_ctrl);

    lv_obj_t *b_pair = lv_button_create(s_scr_menu);
    lv_obj_set_pos(b_pair, 220, 62);
    lv_obj_set_size(b_pair, 166, 36);
    lv_obj_set_style_radius(b_pair, 10, 0);
    lv_obj_set_style_bg_color(b_pair, lv_color_hex(kAccentDark), 0);
    lv_obj_set_style_shadow_width(b_pair, 0, 0);
    lv_obj_add_event_cb(b_pair, [](lv_event_t *) {
        emu_hal::haptic_click();
        emu_hal::ext_pad_start_pairing(15000);
        update_menu_ctrl_labels();
    }, LV_EVENT_CLICKED, nullptr);
    s_lbl_menu_pair = lv_label_create(b_pair);
    lv_obj_set_style_text_font(s_lbl_menu_pair, &lv_font_montserrat_14, 0);
    lv_obj_center(s_lbl_menu_pair);

    update_menu_ctrl_labels();

    lv_obj_t *list = lv_obj_create(s_scr_menu);
    lv_obj_set_size(list, 376, 326);
    lv_obj_align(list, LV_ALIGN_TOP_MID, 0, 106);
    lv_obj_set_style_bg_opa(list, LV_OPA_TRANSP, 0);
    lv_obj_set_style_border_width(list, 0, 0);
    lv_obj_set_style_pad_all(list, 4, 0);
    lv_obj_set_style_pad_row(list, 8, 0);
    lv_obj_set_flex_flow(list, LV_FLEX_FLOW_COLUMN);

    if (s_roms.empty()) {
        lv_obj_t *hint = lv_label_create(list);
        lv_label_set_text(hint,
            "Nenhuma ROM .md/.bin/.gen/.smd encontrada.\n"
            "Copie jogos para /sdcard/roms/md/ pelo Web Server.");
        lv_obj_set_style_text_font(hint, &lv_font_montserrat_16, 0);
        lv_obj_set_style_text_color(hint, lv_color_hex(0x94A3B8), 0);
        lv_label_set_long_mode(hint, LV_LABEL_LONG_WRAP);
        lv_obj_set_width(hint, 352);
    } else {
        for (size_t i = 0; i < s_roms.size(); i++) {
            lv_obj_t *btn = lv_button_create(list);
            lv_obj_set_size(btn, lv_pct(100), 48);
            lv_obj_set_style_radius(btn, 12, 0);
            lv_obj_set_style_bg_color(btn, lv_color_hex(0x111827), 0);
            lv_obj_set_style_border_color(btn, lv_color_hex(0x1E293B), 0);
            lv_obj_set_style_border_width(btn, 1, 0);
            lv_obj_set_user_data(btn, reinterpret_cast<void *>(i));
            lv_obj_add_event_cb(btn, [](lv_event_t *e) {
                auto idx = reinterpret_cast<size_t>(
                    lv_obj_get_user_data(static_cast<lv_obj_t *>(lv_event_get_target(e))));
                emu_hal::haptic_click();
                s_launch_idx.store(static_cast<int>(idx));
            }, LV_EVENT_CLICKED, nullptr);

            lv_obj_t *l = lv_label_create(btn);
            lv_label_set_text(l, s_roms[i].display_name.c_str());
            lv_obj_set_style_text_font(l, &lv_font_montserrat_16, 0);
            lv_obj_set_style_text_color(l, lv_color_white(), 0);
            lv_label_set_long_mode(l, LV_LABEL_LONG_DOT);
            lv_obj_set_width(l, 336);
            lv_obj_align(l, LV_ALIGN_LEFT_MID, 6, 0);
        }
    }

    lv_obj_t *btn_exit = lv_button_create(s_scr_menu);
    lv_obj_set_size(btn_exit, 316, 44);
    lv_obj_align(btn_exit, LV_ALIGN_BOTTOM_MID, 0, -24);
    lv_obj_set_style_radius(btn_exit, 12, 0);
    lv_obj_set_style_bg_color(btn_exit, lv_color_hex(0x334155), 0);
    lv_obj_add_event_cb(btn_exit, [](lv_event_t *) {
        s_exit_factory.store(true);
    }, LV_EVENT_CLICKED, nullptr);
    lv_obj_t *el = lv_label_create(btn_exit);
    lv_label_set_text(el, LV_SYMBOL_LEFT " Voltar ao Factory OS");
    lv_obj_set_style_text_font(el, &lv_font_montserrat_16, 0);
    lv_obj_center(el);

    lv_screen_load(s_scr_menu);
    if (old) lv_obj_delete(old);
    emu_hal::display_unlock();
}

void build_play_screen(void)
{
    if (!emu_hal::display_lock(500)) return;

    lv_obj_t *old = s_scr_play;
    s_scr_play = lv_obj_create(nullptr);
    lv_obj_set_style_bg_color(s_scr_play, lv_color_black(), 0);
    lv_obj_clear_flag(s_scr_play, LV_OBJ_FLAG_SCROLLABLE);

    lv_obj_t *frame = lv_obj_create(s_scr_play);
    lv_obj_set_pos(frame, kPortX - 2, kPortY - 2);
    lv_obj_set_size(frame, kPortW + 4, kPortH + 4);
    lv_obj_set_style_bg_color(frame, lv_color_black(), 0);
    lv_obj_set_style_border_color(frame, lv_color_hex(0x334155), 0);
    lv_obj_set_style_border_width(frame, 1, 0);
    lv_obj_set_style_radius(frame, 0, 0);
    lv_obj_clear_flag(frame, static_cast<lv_obj_flag_t>(LV_OBJ_FLAG_SCROLLABLE | LV_OBJ_FLAG_CLICKABLE));

    // Barra superior simetrica: MENU e START
    make_pill_visual(s_scr_play,  96, 10, 96, 28, "MENU",  kAccentDark);
    make_pill_visual(s_scr_play, 218, 10, 96, 28, "START", 0x1E293B);

    // D-Pad a esquerda
    lv_obj_t *dp_h = lv_obj_create(s_scr_play);
    lv_obj_set_pos(dp_h, 92 - 62, 414 - 21);
    lv_obj_set_size(dp_h, 124, 42);
    lv_obj_set_style_radius(dp_h, 8, 0);
    lv_obj_set_style_bg_color(dp_h, lv_color_hex(0x1E293B), 0);
    lv_obj_set_style_border_color(dp_h, lv_color_hex(0x475569), 0);
    lv_obj_set_style_border_width(dp_h, 2, 0);
    lv_obj_clear_flag(dp_h, static_cast<lv_obj_flag_t>(LV_OBJ_FLAG_SCROLLABLE | LV_OBJ_FLAG_CLICKABLE));

    lv_obj_t *dp_v = lv_obj_create(s_scr_play);
    lv_obj_set_pos(dp_v, 92 - 21, 414 - 62);
    lv_obj_set_size(dp_v, 42, 124);
    lv_obj_set_style_radius(dp_v, 8, 0);
    lv_obj_set_style_bg_color(dp_v, lv_color_hex(0x1E293B), 0);
    lv_obj_set_style_border_color(dp_v, lv_color_hex(0x475569), 0);
    lv_obj_set_style_border_width(dp_v, 2, 0);
    lv_obj_clear_flag(dp_v, static_cast<lv_obj_flag_t>(LV_OBJ_FLAG_SCROLLABLE | LV_OBJ_FLAG_CLICKABLE));

    // Arco classico Mega Drive: A / B / C
    make_round_visual(s_scr_play, 224, 434, 56, "A", 0x1E293B, kAccentLight);
    make_round_visual(s_scr_play, 292, 412, 56, "B", 0x1E293B, kAccentLight);
    make_round_visual(s_scr_play, 358, 386, 56, "C", 0x047857, 0x6EE7B7);

    // Overlay de pausa
    s_pause_ov = lv_obj_create(s_scr_play);
    lv_obj_set_size(s_pause_ov, 350, 416);
    lv_obj_center(s_pause_ov);
    lv_obj_set_style_bg_color(s_pause_ov, lv_color_hex(0x0F172A), 0);
    lv_obj_set_style_border_color(s_pause_ov, lv_color_hex(kAccentMain), 0);
    lv_obj_set_style_border_width(s_pause_ov, 2, 0);
    lv_obj_set_style_radius(s_pause_ov, 18, 0);
    lv_obj_set_style_pad_all(s_pause_ov, 10, 0);
    lv_obj_set_style_pad_row(s_pause_ov, 6, 0);
    lv_obj_set_flex_flow(s_pause_ov, LV_FLEX_FLOW_COLUMN);
    lv_obj_add_flag(s_pause_ov, LV_OBJ_FLAG_HIDDEN);

    s_lbl_status = lv_label_create(s_pause_ov);
    lv_label_set_text(s_lbl_status, "Jogo pausado");
    lv_obj_set_style_text_font(s_lbl_status, &lv_font_montserrat_16, 0);
    lv_obj_set_style_text_color(s_lbl_status, lv_color_hex(kAccentLight), 0);

    auto add_pbtn = [&](const char *txt, uint32_t col, lv_event_cb_t cb) -> lv_obj_t * {
        lv_obj_t *b = lv_button_create(s_pause_ov);
        lv_obj_set_size(b, lv_pct(100), 36);
        lv_obj_set_style_radius(b, 10, 0);
        lv_obj_set_style_bg_color(b, lv_color_hex(col), 0);
        lv_obj_set_style_shadow_width(b, 0, 0);
        lv_obj_add_event_cb(b, cb, LV_EVENT_CLICKED, nullptr);
        lv_obj_t *l = lv_label_create(b);
        lv_label_set_text(l, txt);
        lv_obj_set_style_text_font(l, &lv_font_montserrat_14, 0);
        lv_obj_center(l);
        return l;
    };

    add_pbtn("Continuar", 0x059669, [](lv_event_t *) {
        s_resume_req.store(true);
    });

    s_lbl_vol = add_pbtn("Volume: 75%", 0x1E293B, [](lv_event_t *) {
        int v = (s_volume_pct.load() + 25) % 125;
        s_volume_pct.store(v);
        s_audio_on.store(v > 0);
        if (s_lbl_vol) lv_label_set_text_fmt(s_lbl_vol, "Volume: %d%%", v);
    });

    s_lbl_pause_ctrl = add_pbtn("Ctrl Ext: Parear", kAccentDark, [](lv_event_t *) {
        emu_hal::ext_pad_start_pairing(15000);
        update_pause_ctrl_label();
        set_pause_status("Aguardando controle (15s)...");
    });

    add_pbtn("Salvar Estado", 0x0284C7, [](lv_event_t *) {
        std::string p = make_save_path(".sta");
        set_pause_status(md_save_state_file(p.c_str()) ? "Estado salvo!" : "Falha ao salvar");
    });

    add_pbtn("Carregar Estado", 0x4F46E5, [](lv_event_t *) {
        std::string p = make_save_path(".sta");
        set_pause_status(md_load_state_file(p.c_str()) ? "Estado carregado!" : "Sem estado salvo");
    });

    add_pbtn("Resetar Jogo", 0x475569, [](lv_event_t *) {
        s_reset_req.store(true);
        s_resume_req.store(true);
    });

    add_pbtn("Trocar ROM", 0x92400E, [](lv_event_t *) {
        s_exit_game.store(true);
    });

    add_pbtn("Voltar ao Factory OS", 0x991B1B, [](lv_event_t *) {
        s_exit_game.store(true);
        s_exit_factory.store(true);
    });

    lv_screen_load(s_scr_play);
    if (old) lv_obj_delete(old);
    emu_hal::display_unlock();
}

// ============================================================
// CICLO DE VIDA DA SESSAO DE JOGO
// ============================================================
void stop_game_session(void)
{
    s_running.store(false, std::memory_order_release);
    s_paused.store(false, std::memory_order_release);
    if (s_video_task) xTaskNotifyGive(s_video_task);

    while (s_emu_task || s_video_task || s_audio_task || s_input_task) {
        vTaskDelay(pdMS_TO_TICKS(15));
    }

    s_audio_async.store(false, std::memory_order_release);
    if (s_aud_queue) xQueueReset(s_aud_queue);
    s_aud_slot_busy[0].store(false, std::memory_order_release);
    s_aud_slot_busy[1].store(false, std::memory_order_release);

    emu_hal::display_pause_lvgl(false);
    emu_hal::audio_stop();

    if (s_rom_buf) {
        free(s_rom_buf);
        s_rom_buf  = nullptr;
        s_rom_size = 0;
        ROM_DATA   = nullptr;
    }

    s_landscape.store(false, std::memory_order_relaxed);
    s_last_land_w = 0;
    emu_hal::ext_pad_set_status("MD", true);
}

bool start_game_session(const RomEntry &rom)
{
    s_cur_rom_base = rom.display_name;
    s_exit_game.store(false);
    s_menu_req.store(false);
    s_resume_req.store(false);
    s_reset_req.store(false);
    s_emu_is_paused.store(false);
    s_video_busy.store(false);
    s_blit_idx.store(-1);
    s_pad_state.store(0);
    s_clear_screen_req.store(false);
    s_audio_async.store(false, std::memory_order_release);
    s_aud_c1_cyc.store(0, std::memory_order_relaxed);
    s_aud_c1_frames.store(0, std::memory_order_relaxed);
    s_last_land_w = 0;

    // Aloca buffers de video 8-bit em PSRAM (+320 bytes de margem p/ overdraw H32)
    for (int i = 0; i < 2; i++) {
        if (!s_md_fb_raw[i]) {
            s_md_fb_raw[i] = static_cast<uint8_t *>(
                heap_caps_calloc(320 * 242, 1, MALLOC_CAP_SPIRAM | MALLOC_CAP_8BIT));
            if (s_md_fb_raw[i]) s_md_fb[i] = s_md_fb_raw[i] + 320;
        } else {
            memset(s_md_fb_raw[i], 0, 320 * 242);
        }
    }

    if (!VRAM) {
        VRAM = static_cast<unsigned char *>(
            heap_caps_calloc(VRAM_MAX_SIZE, 1, MALLOC_CAP_SPIRAM | MALLOC_CAP_8BIT));
    } else {
        memset(VRAM, 0, VRAM_MAX_SIZE);
    }

    if (!s_audio_buf) {
        s_audio_buf = static_cast<int16_t *>(
            heap_caps_calloc(kMaxStereoFrames * 2, sizeof(int16_t),
                             MALLOC_CAP_SPIRAM | MALLOC_CAP_8BIT));
    }

    for (int i = 0; i < 2; i++) {
        if (!s_dma_buf[i]) {
            s_dma_buf[i] = static_cast<uint16_t *>(
                heap_caps_calloc(kDmaBufPixels, sizeof(uint16_t),
                                 MALLOC_CAP_DMA | MALLOC_CAP_INTERNAL));
        }
        if (!s_aud_jobs[i].events) {
            s_aud_jobs[i].events = static_cast<AudioEvent *>(
                heap_caps_malloc(kMaxAudioEvents * sizeof(AudioEvent),
                                 MALLOC_CAP_SPIRAM | MALLOC_CAP_8BIT));
        }
        s_aud_jobs[i].count = 0;
        s_aud_slot_busy[i].store(false, std::memory_order_release);
    }

    if (!s_aud_queue) s_aud_queue = xQueueCreate(2, sizeof(int));
    else              xQueueReset(s_aud_queue);

    if (!s_md_fb[0] || !s_md_fb[1] || !VRAM || !s_audio_buf ||
        !s_dma_buf[0] || !s_dma_buf[1] ||
        !s_aud_jobs[0].events || !s_aud_jobs[1].events || !s_aud_queue) {
        ESP_LOGE(kTag, "Memoria insuficiente para buffers de video/audio/VRAM");
        return false;
    }

    // Carrega ROM para PSRAM alinhada a 64 KB (exigido pelo mapper do gwenesis)
    FILE *f = fopen(rom.full_path.c_str(), "rb");
    if (!f) {
        ESP_LOGE(kTag, "Falha ao abrir ROM: %s", rom.full_path.c_str());
        return false;
    }
    fseek(f, 0, SEEK_END);
    long fsz = ftell(f);
    fseek(f, 0, SEEK_SET);

    if (fsz <= 0 || fsz > MAX_ROM_SIZE) {
        ESP_LOGE(kTag, "Tamanho de ROM invalido (%ld B): %s", fsz, rom.full_path.c_str());
        fclose(f);
        return false;
    }

    size_t rom_bytes  = static_cast<size_t>(fsz);
    size_t alloc_size = (rom_bytes + 0xFFFFU) & ~0xFFFFU;
    if (alloc_size < 0x10000U) alloc_size = 0x10000U;

    s_rom_buf = static_cast<uint8_t *>(
        heap_caps_calloc(1, alloc_size, MALLOC_CAP_SPIRAM | MALLOC_CAP_8BIT));
    if (!s_rom_buf) {
        ESP_LOGE(kTag, "PSRAM insuficiente para ROM (%u B)", (unsigned)alloc_size);
        fclose(f);
        return false;
    }

    size_t rd = fread(s_rom_buf, 1, rom_bytes, f);
    fclose(f);
    if (rd != rom_bytes) {
        ESP_LOGE(kTag, "Leitura incompleta da ROM (%u/%u B)", (unsigned)rd, (unsigned)rom_bytes);
        free(s_rom_buf);
        s_rom_buf = nullptr;
        return false;
    }
    s_rom_size = (rom_bytes + 1U) & ~1U; // garante tamanho par p/ ROM_SWAP

    init_video_tables();

    ESP_LOGI(kTag, "Carregando cartucho (%u B, alloc=%u B)...",
             (unsigned)rom_bytes, (unsigned)alloc_size);
    load_cartridge(s_rom_buf, s_rom_size);
    if (!s_core_powered) {
        power_on();
        s_core_powered = true;
    }
    reset_emulation();
    YM2612_SyncShadowFromChip();

    emu_hal::audio_set_boost(100); // Ganho + soft-clipper aplicados direto no mixer FM+PSG
    emu_hal::audio_start(kAudioRate);

    build_play_screen();
    emu_hal::ext_pad_set_status("MD", false);

    s_paused.store(true, std::memory_order_release);
    s_audio_async.store(true, std::memory_order_release);
    s_running.store(true, std::memory_order_release);

    // Core 1: audio YM2612/PSG (prio 5) + video (prio 4)
    // Core 0: input (prio 6) + emulacao 68K/Z80/VDP (prio 2)
    BaseType_t ok_inp = xTaskCreatePinnedToCore(input_poll_task_fn, "md_input", 3072, nullptr, 6, &s_input_task, 0);
    BaseType_t ok_vid = xTaskCreatePinnedToCore(video_task_fn,      "md_video", 4096, nullptr, 4, &s_video_task, 1);
    BaseType_t ok_aud = xTaskCreatePinnedToCore(audio_task_fn,      "md_audio", 4096, nullptr, 5, &s_audio_task, 1);
    BaseType_t ok_emu = xTaskCreatePinnedToCore(emu_task_fn,        "md_emu",   8192, nullptr, 2, &s_emu_task,   0);

    if (ok_inp != pdPASS || ok_vid != pdPASS || ok_aud != pdPASS || ok_emu != pdPASS) {
        ESP_LOGE(kTag, "Falha ao criar tasks (inp=%d vid=%d aud=%d emu=%d, interno=%u B)",
                 (int)ok_inp, (int)ok_vid, (int)ok_aud, (int)ok_emu,
                 (unsigned)heap_caps_get_free_size(MALLOC_CAP_INTERNAL));
        stop_game_session();
        return false;
    }

    apply_orientation_surface(emu_hal::ext_pad_is_connected(), false);
    s_paused.store(false, std::memory_order_release);

    ESP_LOGI(kTag, "Mega Drive rodando: %s (land=%d, interno_livre=%u B, psram_livre=%u B)",
             rom.display_name.c_str(),
             s_landscape.load() ? 1 : 0,
             (unsigned)heap_caps_get_free_size(MALLOC_CAP_INTERNAL),
             (unsigned)heap_caps_get_free_size(MALLOC_CAP_SPIRAM));
    return true;
}

} // namespace

// ============================================================
// CALLBACKS EXIGIDOS PELO GWENESIS (extern "C")
// ============================================================
extern "C" {

int md_audio_async_enabled(void)
{
    return s_audio_async.load(std::memory_order_relaxed) ? 1 : 0;
}

void md_audio_enqueue_ym(unsigned int a, unsigned int v, int target)
{
    AudioFrameJob &job = s_aud_jobs[s_cur_aud_write_slot];
    if (job.count < kMaxAudioEvents) {
        AudioEvent &ev = job.events[job.count++];
        ev.target = target;
        ev.type   = kAudEvtYm;
        ev.addr   = static_cast<uint8_t>(a & 0x3U);
        ev.val    = static_cast<uint8_t>(v & 0xFFU);
    }
}

void md_audio_enqueue_psg(int data, int target)
{
    AudioFrameJob &job = s_aud_jobs[s_cur_aud_write_slot];
    if (job.count < kMaxAudioEvents) {
        AudioEvent &ev = job.events[job.count++];
        ev.target = target;
        ev.type   = kAudEvtPsg;
        ev.addr   = 0;
        ev.val    = static_cast<uint8_t>(data & 0xFFU);
    }
}

typedef struct {
    char     key[28];
    uint32_t length;
} md_svar_t;

void gwenesis_io_get_buttons(void)
{
    uint8_t state = s_pad_state.load(std::memory_order_relaxed);
    for (int i = 0; i < 8; i++) {
        if (state & (1U << i)) gwenesis_io_pad_press_button(0, i);
        else                   gwenesis_io_pad_release_button(0, i);
    }
}

SaveState *saveGwenesisStateOpenForRead(const char *)
{
    return reinterpret_cast<SaveState *>(1);
}

SaveState *saveGwenesisStateOpenForWrite(const char *)
{
    return reinterpret_cast<SaveState *>(1);
}

void saveGwenesisStateGetBuffer(SaveState *, const char *tagName, void *buffer, int length)
{
    if (!s_savestate_fp || length <= 0) {
        s_savestate_errors++;
        return;
    }
    long initial_pos = ftell(s_savestate_fp);
    bool from_start  = false;
    md_svar_t var;

    while (!from_start || ftell(s_savestate_fp) < initial_pos) {
        if (fread(&var, sizeof(md_svar_t), 1, s_savestate_fp) != 1) {
            if (!from_start) {
                fseek(s_savestate_fp, 0, SEEK_SET);
                from_start = true;
                continue;
            }
            break;
        }
        if (strncmp(var.key, tagName, sizeof(var.key)) == 0) {
            size_t to_read = std::min(static_cast<size_t>(var.length), static_cast<size_t>(length));
            if (fread(buffer, 1, to_read, s_savestate_fp) != to_read) {
                s_savestate_errors++;
            }
            if (var.length > to_read) {
                fseek(s_savestate_fp, static_cast<long>(var.length - to_read), SEEK_CUR);
            }
            return;
        }
        fseek(s_savestate_fp, static_cast<long>(var.length), SEEK_CUR);
    }
    ESP_LOGW(kTag, "Savestate key nao encontrada: %s", tagName);
    s_savestate_errors++;
}

void saveGwenesisStateSetBuffer(SaveState *, const char *tagName, void *buffer, int length)
{
    if (!s_savestate_fp || length <= 0) {
        s_savestate_errors++;
        return;
    }
    md_svar_t var = {};
    var.length = static_cast<uint32_t>(length);
    strncpy(var.key, tagName, sizeof(var.key) - 1);
    if (fwrite(&var, sizeof(var), 1, s_savestate_fp) != 1 ||
        fwrite(buffer, 1, static_cast<size_t>(length), s_savestate_fp) != static_cast<size_t>(length)) {
        s_savestate_errors++;
    }
}

int saveGwenesisStateGet(SaveState *state, const char *tagName)
{
    int value = 0;
    saveGwenesisStateGetBuffer(state, tagName, &value, sizeof(int));
    return value;
}

void saveGwenesisStateSet(SaveState *state, const char *tagName, int value)
{
    saveGwenesisStateSetBuffer(state, tagName, &value, sizeof(int));
}

// ============================================================
// ENTRY POINT
// ============================================================
void app_main(void)
{
    emu_hal::arm_factory_fallback_boot();

    ESP_LOGI(kTag, "Iniciando apt_md...");
    if (!emu_hal::init()) {
        emu_hal::reboot_to_factory();
    }
    emu_hal::ext_pad_set_status("MD", true);

    apt_splash::SplashScreen splash;
    if (emu_hal::display_lock(500)) {
        splash.show({
            .app_id          = "md",
            .title           = "Mega Drive",
            .subtitle        = "Gwenesis 16-bit",
            .fallback_symbol = LV_SYMBOL_PLAY,
            .accent_hex      = kAccentMain,
            .min_duration_ms = 1300,
        });
        emu_hal::display_unlock();
    }

    scan_roms();
    splash.waitRemaining();
    build_menu_screen();
    if (emu_hal::display_lock(300)) {
        splash.cleanup();
        emu_hal::display_unlock();
    }

    int ui_ticks = 0;

    while (true) {
        if (s_exit_factory.load() && !s_running.load()) {
            emu_hal::reboot_to_factory();
        }

        int launch = s_launch_idx.exchange(-1);
        if (launch >= 0 && launch < static_cast<int>(s_roms.size())) {
            if (!start_game_session(s_roms[launch])) {
                emu_hal::display_pause_lvgl(false);
                build_menu_screen();
            }
        }

        if (s_running.load()) {
            if (s_menu_req.exchange(false)) {
                if (s_paused.load()) resume_game_from_pause();
                else                 open_pause_menu();
            }

            if (s_resume_req.exchange(false)) {
                if (s_paused.load()) resume_game_from_pause();
            }

            if (!s_paused.load()) {
                bool want_land = emu_hal::ext_pad_is_connected();
                if (want_land != s_landscape.load(std::memory_order_relaxed)) {
                    ESP_LOGI(kTag, "Alternando orientacao -> land=%d", want_land ? 1 : 0);
                    pause_emu_sync();
                    apply_orientation_surface(want_land, true);
                    s_paused.store(false, std::memory_order_release);
                }
            }

            if (s_exit_game.exchange(false)) {
                stop_game_session();
                if (s_exit_factory.load()) {
                    emu_hal::reboot_to_factory();
                }
                scan_roms();
                build_menu_screen();
            }
        } else if ((++ui_ticks % 16) == 0) {
            if (emu_hal::display_lock(50)) {
                update_menu_ctrl_labels();
                emu_hal::display_unlock();
            }
            emu_hal::ext_pad_set_status("MD", true);
        }

        vTaskDelay(pdMS_TO_TICKS(30));
    }
}

} // extern "C"

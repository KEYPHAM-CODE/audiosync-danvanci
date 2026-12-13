import os
import re
import sys
import time
import uuid
import json
import wave
import shutil
import socket
import hashlib
import threading
import webbrowser
import unicodedata
import subprocess
from pathlib import Path
from collections import deque
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import xml.etree.ElementTree as ET
from xml.dom import minidom

import numpy as np
from scipy.fft import rfft, irfft, next_fast_len
from scipy.signal import stft
from scipy.ndimage import uniform_filter1d

try:
    import webview
    HAS_WEBVIEW = True
except Exception:
    webview = None
    HAS_WEBVIEW = False

# ==============================================================================
# 1. CAU HINH HE THONG & LOI DSP CHINH XAC CAO (v6.0 - Engine compat v5.x)
# ==============================================================================
APP_VERSION = "v6.0 Precision Audio-Video Sync"
PREFS_FILE = Path.home() / ".audiosync_pro_v6_prefs.json"

RAW_SR = 8000
FP_NPERSEG = 64
FP_NOVERLAP = 32
FP_HOP = FP_NPERSEG - FP_NOVERLAP   # 32 mau
FP_SR = RAW_SR // FP_HOP            # 250 Hz (4.0 ms / buoc)
PPRO_TICKS_PER_SEC = 254016000000

VIDEO_EXTS = {".mp4", ".mov", ".mxf", ".mkv", ".avi", ".mts", ".m2ts"}
AUDIO_EXTS = {".wav", ".mp3", ".m4a", ".aac", ".flac", ".aif", ".aiff"}
MEDIA_EXTS = VIDEO_EXTS | AUDIO_EXTS

FP_CACHE_DIRNAME = ".audiosync_cache_v6"
LEGACY_DIRS = {
    "_DriftFixed_Audio", ".spectral_cache_v4", ".audiosync_cache_v5",
    FP_CACHE_DIRNAME, ".git", "__pycache__", "build", "dist"
}

AUTO_GRAPH_MASTER = "__AUTO_GRAPH__"
WIN_NO_WINDOW = subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0

DUR_RE = re.compile(r"Duration:\s*(\d+):(\d+):(\d+(?:\.\d+)?)")
VID_STREAM_RE = re.compile(r"Stream\s+#\d+:\d+.*?Video:.*?,\s*(\d{2,5})x(\d{2,5})\b([^\n]*)")
FPS_RE = re.compile(r"(\d+(?:\.\d+)?)\s*fps")
TBR_RE = re.compile(r"(\d+(?:\.\d+)?)\s*tbr")
AUD_STREAM_RE = re.compile(r"Stream\s+#\d+:\d+.*?Audio:.*?,\s*(\d+)\s*Hz,\s*([^,\n]+)")


def _resolve_bundled_bin(name: str) -> str:
    exe = f"{name}.exe" if sys.platform == "win32" else name
    if hasattr(sys, "_MEIPASS"):
        p = Path(sys._MEIPASS) / exe
        if p.is_file():
            return str(p)
    bases = [Path(sys.executable).resolve().parent] + (
        [Path(__file__).resolve().parent] if "__file__" in globals() else []
    )
    for base in bases:
        cand = base / exe
        if cand.is_file():
            return str(cand)
    found = shutil.which(name) or shutil.which(exe)
    if found:
        return found
    if sys.platform == "win32":
        local_app = os.environ.get("LOCALAPPDATA", "")
        if local_app:
            winget_dir = Path(local_app) / "Microsoft" / "WinGet" / "Packages"
            if winget_dir.is_dir():
                hits = list(winget_dir.rglob(exe))
                if hits:
                    return str(hits[0])
    return name


FFMPEG_BIN = _resolve_bundled_bin("ffmpeg")
FFPROBE_BIN = _resolve_bundled_bin("ffprobe")

FPS_PRESETS = {
    "23.976": (24,  "TRUE",  24000.0 / 1001.0),
    "24":     (24,  "FALSE", 24.0),
    "25":     (25,  "FALSE", 25.0),
    "29.97":  (30,  "TRUE",  30000.0 / 1001.0),
    "30":     (30,  "FALSE", 30.0),
    "48":     (48,  "FALSE", 48.0),
    "50":     (50,  "FALSE", 50.0),
    "59.94":  (60,  "TRUE",  60000.0 / 1001.0),
    "60":     (60,  "FALSE", 60.0),
    "100":    (100, "FALSE", 100.0),
    "119.88": (120, "TRUE",  120000.0 / 1001.0),
    "120":    (120, "FALSE", 120.0),
}

SEARCH_ACCURACY_CFG = {
    "fast":    {"top_k": 2, "time_mult": 0.75},
    "optimal": {"top_k": 3, "time_mult": 1.00},
    "max":     {"top_k": 5, "time_mult": 1.45},
}

ROLE_DEFS = {
    "MIXER": {
        "label": "Mixer / Soundboard", "short": "MIXER", "v_prio": None, "a_prio": 10,
        "v_color_res": None, "a_color_res": "Green", "v_color_ppro": None, "a_color_ppro": "Forest",
        "stroke": "#10B981", "fill": "#DCFCE7", "wave": "#34D399", "text": "#065F46", "badge": "#A7F3D0",
        "default_audio": "clean",
    },
    "LAV": {
        "label": "Mic cài áo / Wireless", "short": "MIC CÀI ÁO", "v_prio": None, "a_prio": 20,
        "v_color_res": None, "a_color_res": "Teal", "v_color_ppro": None, "a_color_ppro": "Caribbean",
        "stroke": "#14B8A6", "fill": "#CCFBF1", "wave": "#2DD4BF", "text": "#115E59", "badge": "#99F6E4",
        "default_audio": "clean",
    },
    "AMBIENT_REC": {
        "label": "Recorder / Boom", "short": "RECORDER", "v_prio": None, "a_prio": 30,
        "v_color_res": None, "a_color_res": "Purple", "v_color_ppro": None, "a_color_ppro": "Lavender",
        "stroke": "#A855F7", "fill": "#F3E8FF", "wave": "#C084FC", "text": "#6B21A8", "badge": "#E9D5FF",
        "default_audio": "clean",
    },
    "CAM_MAIN": {
        "label": "Máy chính (Cam A)", "short": "CAM CHÍNH", "v_prio": 10, "a_prio": 80,
        "v_color_res": "Blue", "a_color_res": "Tan", "v_color_ppro": "Cerulean", "a_color_ppro": "Tan",
        "stroke": "#3B82F6", "fill": "#DBEAFE", "wave": "#60A5FA", "text": "#1E40AF", "badge": "#BFDBFE",
        "default_audio": "mute",
    },
    "CAM_SUB": {
        "label": "Máy phụ (Cam B/C)", "short": "CAM PHỤ", "v_prio": 20, "a_prio": 85,
        "v_color_res": "Orange", "a_color_res": "Tan", "v_color_ppro": "Mango", "a_color_ppro": "Tan",
        "stroke": "#F97316", "fill": "#FFEDD5", "wave": "#FB923C", "text": "#9A3412", "badge": "#FED7AA",
        "default_audio": "mute",
    },
    "DRONE": {
        "label": "Flycam / B-Roll", "short": "FLYCAM", "v_prio": 30, "a_prio": 88,
        "v_color_res": "Yellow", "a_color_res": "Tan", "v_color_ppro": "Rose", "a_color_ppro": "Tan",
        "stroke": "#EC4899", "fill": "#FCE7F3", "wave": "#F472B6", "text": "#9D174D", "badge": "#FBCFE8",
        "default_audio": "strip",
    },
}


# ==============================================================================
# 2. GIAI MA CHONG HUY PHA STEREO, ZERO-PHASE BANDPASS & VAN TAY 4 BANG TAN
# ==============================================================================
def strip_vn_accents(text: str) -> str:
    text = text.replace("đ", "d").replace("Đ", "D")
    nfkd = unicodedata.normalize("NFKD", text)
    return "".join(ch for ch in nfkd if not unicodedata.combining(ch))


def format_duration_vi(seconds: float) -> str:
    seconds = max(0.1, float(seconds))
    if seconds < 1.0:
        return "< 1 giây"
    if seconds < 60.0:
        return f"~{seconds:.1f} giây"
    mins = int(seconds // 60)
    secs = int(round(seconds % 60))
    return f"~{mins} phút {secs:02d} giây"


def get_cache_key_for_file(path: Path, st_stat=None) -> str:
    if st_stat is None:
        st_stat = path.stat()
    sig_str = f"v6|{path.resolve()}|{st_stat.st_size}|{st_stat.st_mtime_ns}"
    return hashlib.sha1(sig_str.encode("utf-8")).hexdigest()[:20]


def auto_discover_tracks(root_dir: Path) -> tuple:
    subdirs = sorted([
        d for d in root_dir.iterdir()
        if d.is_dir() and d.name not in LEGACY_DIRS and not d.name.startswith(".")
    ])
    tracks = {}
    for d in subdirs:
        files = sorted(
            [
                f for f in d.rglob("*")
                if f.is_file() and f.suffix.lower() in MEDIA_EXTS
                and not any(part in LEGACY_DIRS or part.startswith(".") for part in f.relative_to(root_dir).parts)
            ],
            key=lambda x: (x.name.lower(), x.stat().st_mtime)
        )
        if files:
            tracks[d.name] = files
    if tracks:
        return tracks, False

    # Thu muc phang: dat moi file 1 nhom tam hoac tach theo tien to + cho phep khop tu do
    flat_files = sorted(
        [f for f in root_dir.iterdir() if f.is_file() and f.suffix.lower() in MEDIA_EXTS],
        key=lambda x: (x.name.lower(), x.stat().st_mtime)
    )
    for idx, fp in enumerate(flat_files, start=1):
        is_aud = fp.suffix.lower() in AUDIO_EXTS
        tag = f"Audio_{idx:02d}_{fp.stem[:12]}" if is_aud else f"Cam_{idx:02d}_{fp.stem[:12]}"
        tracks[tag] = [fp]
    return tracks, True


def classify_device_folder(folder_name: str, has_video_files: bool) -> tuple:
    clean_ascii = strip_vn_accents(folder_name).lower()
    slug = re.sub(r"[^a-z0-9]+", "_", clean_ascii).strip("_")
    tokens = set(slug.split("_")) if slug else set()

    if not has_video_files:
        mixer_tokens = {"mixer", "mix", "soundboard", "board", "console", "line", "lineout", "pa", "foh", "banmix", "zoom", "tascam"}
        mixer_phrases = ("ban_mix", "line_out", "line_in", "master_audio", "main_audio", "am_thanh_ban")
        if (tokens & mixer_tokens) or any(p in slug for p in mixer_phrases):
            return "MIXER", "clean"
        lav_tokens = {"lav", "lavalier", "caiao", "dji", "rode", "hollyland", "lark", "saramonic", "sennheiser", "wireless", "tx", "tx1", "tx2", "rx", "mc", "host", "speaker"}
        lav_phrases = ("cai_ao", "khong_day", "chu_re", "co_dau", "phat_bieu", "mic_1", "mic_2")
        if (tokens & lav_tokens) or any(p in slug for p in lav_phrases) or "mic" in tokens:
            return "LAV", "clean"
        return "AMBIENT_REC", "clean"

    if tokens & {"drone", "flycam", "mavic", "air3", "mini3", "mini4", "fpv", "inspire"}:
        return "DRONE", "strip"

    cam_audio_state = "clean" if ((tokens & {"clean", "xlr", "nomute", "giutieng"}) or any(p in slug for p in ("clean_audio", "keep_audio", "giu_tieng"))) else "mute"
    main_cam_tokens = {"cama", "cam1", "maya", "may1", "main", "primary", "wide", "chinh", "toan", "center"}
    main_cam_phrases = ("cam_a", "cam_01", "cam_1", "may_a", "may_01", "may_1", "may_chinh", "goc_toan", "goc_chinh")
    sub_explicit = (
        bool(tokens & {"camb", "camc", "camd", "cam2", "cam3", "cam4", "mayb", "mayc", "may2", "may3", "phu", "gimbal", "ronin", "close", "can"})
        or any(p in slug for p in ("cam_b", "cam_c", "cam_2", "cam_3", "may_b", "may_2", "may_phu", "goc_can"))
    )
    if not sub_explicit and ((tokens & main_cam_tokens) or any(p in slug for p in main_cam_phrases)):
        return "CAM_MAIN", cam_audio_state
    return "CAM_SUB", cam_audio_state


def make_waveform_thumb(rms_250, in_sec: float = 0.0, out_sec: float = None, n_bins: int = 96) -> list:
    if rms_250 is None or len(rms_250) == 0:
        return []
    s_idx = max(0, int(round(in_sec * FP_SR)))
    e_idx = len(rms_250) if out_sec is None else min(len(rms_250), max(s_idx + 1, int(round(out_sec * FP_SR))))
    sub = rms_250[s_idx:e_idx]
    if len(sub) == 0:
        return []
    if len(sub) <= n_bins:
        vals = sub.astype(np.float32)
    else:
        edges = np.linspace(0, len(sub), n_bins + 1, dtype=np.int64)
        vals = np.array([float(np.max(sub[edges[i]:max(edges[i] + 1, edges[i + 1])])) for i in range(n_bins)], dtype=np.float32)
    p98 = float(np.percentile(vals, 98)) if len(vals) > 0 else 1.0
    if p98 <= 1e-6:
        return [0.08] * len(vals)
    return [round(float(x), 3) for x in np.clip(vals / p98, 0.08, 1.0)]


def prepare_clean_mono_8k(pcm_in: np.ndarray):
    # Chong triet tieu pha Stereo (L = -R khi cam day XLR balanced) & loc thong dai Zero-Phase 180-3800Hz dong nhat cho ca WAV va MP4
    if pcm_in is None or len(pcm_in) == 0:
        return None
    if pcm_in.ndim == 2 and pcm_in.shape[1] >= 2:
        ch0 = pcm_in[:, 0].astype(np.float32)
        ch1 = pcm_in[:, 1].astype(np.float32)
        r0 = float(np.sqrt(np.mean(ch0 * ch0) + 1e-12))
        r1 = float(np.sqrt(np.mean(ch1 * ch1) + 1e-12))
        if r0 < 0.15 * r1:
            mono = ch1
        elif r1 < 0.15 * r0:
            mono = ch0
        else:
            s_plus = 0.5 * (ch0 + ch1)
            s_diff = 0.5 * (ch0 - ch1)
            r_plus = float(np.sqrt(np.mean(s_plus * s_plus) + 1e-12))
            r_diff = float(np.sqrt(np.mean(s_diff * s_diff) + 1e-12))
            mono = s_diff if (r_diff > 1.8 * r_plus) else s_plus
    else:
        mono = pcm_in.reshape(-1).astype(np.float32)

    if len(mono) < RAW_SR:
        return None
    if float(np.max(np.abs(mono))) < 1e-6:
        return None

    n = len(mono)
    n_fft = next_fast_len(n)
    spec = rfft(mono - float(np.mean(mono)), n=n_fft)
    freqs = np.fft.rfftfreq(n_fft, d=1.0 / RAW_SR)
    mask = ((freqs >= 180.0) & (freqs <= 3800.0)).astype(np.float32)
    filtered = irfft(spec * mask, n=n_fft)[:n].astype(np.float32)
    if float(np.std(filtered)) < 1e-6:
        return None
    return filtered


def _try_fast_native_wav_read(path: Path, st_stat):
    if path.suffix.lower() != ".wav":
        return None, None
    try:
        with wave.open(str(path), "rb") as wf:
            if wf.getcomptype() != "NONE":
                return None, None
            n_ch = max(1, wf.getnchannels())
            sr = wf.getframerate()
            sw = wf.getsampwidth()
            n_frames = wf.getnframes()
            if sr <= 0 or n_frames <= 0 or sw not in (2, 3, 4):
                return None, None

            meta = {
                "path": path, "mtime": st_stat.st_mtime, "size_bytes": st_stat.st_size,
                "duration": n_frames / float(sr), "has_video": False, "has_audio": True,
                "width": 1920, "height": 1080, "fps": 0.0, "channels": n_ch, "sample_rate": sr,
            }
            raw_bytes = wf.readframes(n_frames)
            if sw == 2:
                pcm = np.frombuffer(raw_bytes, dtype="<i2").astype(np.float32) / 32768.0
            elif sw == 4:
                pcm = np.frombuffer(raw_bytes, dtype="<i4").astype(np.float32) / 2147483648.0
            else:
                u8 = np.frombuffer(raw_bytes, dtype=np.uint8).reshape(-1, 3)
                i32 = (u8[:, 0].astype(np.int32) | (u8[:, 1].astype(np.int32) << 8) | (u8[:, 2].astype(np.int32) << 16))
                i32 = np.where(i32 & 0x800000, i32 - 0x1000000, i32)
                pcm = i32.astype(np.float32) / 8388608.0

            valid_len = (len(pcm) // n_ch) * n_ch
            frames_2d = pcm[:valid_len].reshape(-1, n_ch)
            keep_ch = min(2, n_ch)
            frames_2d = frames_2d[:, :keep_ch]

            if sr == RAW_SR:
                ds = frames_2d
            elif sr % RAW_SR == 0:
                step = sr // RAW_SR
                trim = (len(frames_2d) // step) * step
                ds = np.mean(frames_2d[:trim].reshape(-1, step, keep_ch), axis=1).astype(np.float32)
            else:
                target_len = int(round(len(frames_2d) * (RAW_SR / float(sr))))
                if target_len < RAW_SR:
                    return meta, None
                x_old = np.linspace(0.0, 1.0, len(frames_2d), endpoint=False)
                x_new = np.linspace(0.0, 1.0, target_len, endpoint=False)
                ds = np.column_stack([np.interp(x_new, x_old, frames_2d[:, c]) for c in range(keep_ch)]).astype(np.float32)

            return meta, prepare_clean_mono_8k(ds)
    except Exception:
        return None, None


def probe_media_exact(path: Path, st_stat, stderr_fallback: str = "") -> dict:
    info = {
        "path": path, "mtime": st_stat.st_mtime, "size_bytes": st_stat.st_size,
        "duration": 0.0, "has_video": False, "has_audio": False,
        "width": 1920, "height": 1080, "fps": 0.0, "channels": 2, "sample_rate": 48000,
    }
    is_audio_ext = path.suffix.lower() in AUDIO_EXTS
    cmd = [
        FFPROBE_BIN, "-v", "error",
        "-show_entries", "format=duration:stream=codec_type,codec_name,disposition,width,height,r_frame_rate,avg_frame_rate,channels,sample_rate,duration",
        "-of", "json", str(path)
    ]
    try:
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, encoding="utf-8", errors="replace", creationflags=WIN_NO_WINDOW)
        if proc.returncode == 0 and proc.stdout.strip():
            data = json.loads(proc.stdout)
            fmt_dur = float(data.get("format", {}).get("duration") or 0.0)
            vid_dur, aud_dur = 0.0, 0.0
            for st in data.get("streams", []):
                ctype = st.get("codec_type")
                cname = str(st.get("codec_name") or "").lower()
                disp = st.get("disposition") or {}
                if disp.get("attached_pic") == 1 or cname in ("mjpeg", "png", "bmp"):
                    continue
                st_dur = float(st.get("duration") or 0.0)
                if ctype == "video" and not is_audio_ext and not info["has_video"]:
                    info["has_video"] = True
                    info["width"] = int(st.get("width") or 1920)
                    info["height"] = int(st.get("height") or 1080)
                    if st_dur > 0.2:
                        vid_dur = st_dur
                    for rate_key in ("avg_frame_rate", "r_frame_rate"):
                        rf = str(st.get(rate_key) or "0/1")
                        if "/" in rf:
                            n, d = rf.split("/", 1)
                            if float(d) > 0 and float(n) > 0:
                                fps_cand = float(n) / float(d)
                                if 10.0 <= fps_cand <= 240.0:
                                    info["fps"] = fps_cand
                                    break
                elif ctype == "audio" and not info["has_audio"]:
                    info["has_audio"] = True
                    info["channels"] = max(1, int(st.get("channels") or 2))
                    info["sample_rate"] = int(st.get("sample_rate") or 48000)
                    if st_dur > 0.2:
                        aud_dur = st_dur
            if info["has_video"] and vid_dur > 0.2:
                info["duration"] = min(vid_dur, aud_dur) if (info["has_audio"] and aud_dur > 0.2) else vid_dur
            elif aud_dur > 0.2:
                info["duration"] = aud_dur
            else:
                info["duration"] = fmt_dur
            if info["duration"] > 0.0:
                return info
    except Exception:
        pass

    if stderr_fallback:
        m_dur = DUR_RE.search(stderr_fallback)
        if m_dur:
            info["duration"] = int(m_dur.group(1)) * 3600.0 + int(m_dur.group(2)) * 60.0 + float(m_dur.group(3))
        if not is_audio_ext:
            m_vid = VID_STREAM_RE.search(stderr_fallback)
            if m_vid:
                info["has_video"] = True
                info["width"], info["height"] = int(m_vid.group(1)), int(m_vid.group(2))
                m_fps = FPS_RE.search(m_vid.group(3)) or TBR_RE.search(m_vid.group(3))
                if m_fps:
                    info["fps"] = float(m_fps.group(1))
        m_aud = AUD_STREAM_RE.search(stderr_fallback)
        if m_aud:
            info["has_audio"] = True
            info["sample_rate"] = int(m_aud.group(1))
            ch_d = m_aud.group(2).strip().lower()
            info["channels"] = 1 if ("mono" in ch_d or ch_d.startswith("1 ")) else 2
    return info


def extract_v6_fingerprint(mono_8k: np.ndarray):
    if mono_8k is None or len(mono_8k) < RAW_SR:
        return None, None
    _, _, zxx = stft(mono_8k, fs=RAW_SR, nperseg=FP_NPERSEG, noverlap=FP_NOVERLAP, boundary="zeros", padded=True)
    mag = np.abs(zxx)
    if mag.shape[1] < FP_SR:
        return None, None

    bands = np.vstack([
        np.mean(mag[2:5, :], axis=0),
        np.mean(mag[5:11, :], axis=0),
        np.mean(mag[11:19, :], axis=0),
        np.mean(mag[19:30, :], axis=0),
    ])
    p90 = np.percentile(bands, 90, axis=1, keepdims=True)
    scale = np.maximum(p90, np.max(bands, axis=1, keepdims=True) * 0.05) + 1e-7
    log_b = np.log1p((bands / scale) * 8.0)

    win_04s = max(5, int(0.4 * FP_SR))
    mod_zm = log_b - uniform_filter1d(log_b, size=win_04s, axis=1)

    sm = uniform_filter1d(log_b, size=3, axis=1)
    att = np.pad(np.maximum(0.0, sm[:, 1:] - sm[:, :-1]), ((0, 0), (1, 0)), mode="edge")
    att_zm = att - uniform_filter1d(att, size=win_04s, axis=1)

    mod_std = np.std(mod_zm, axis=1, keepdims=True) + 1e-7
    att_std = np.std(att_zm, axis=1, keepdims=True) + 1e-7

    fp = (0.65 * (mod_zm / mod_std) + 0.85 * (att_zm / att_std)).astype(np.float32)
    rms_250 = np.mean(log_b, axis=0).astype(np.float32)
    return fp, rms_250


def _quantize_pcm_int16(samples_8k: np.ndarray):
    if samples_8k is None or len(samples_8k) == 0:
        return None
    pk = float(np.max(np.abs(samples_8k))) + 1e-9
    return np.clip((samples_8k / pk) * 32767.0, -32768, 32767).astype(np.int16)


def decode_and_fingerprint_v6(path: Path, cache_root: Path):
    st_stat = path.stat()
    key_hash = get_cache_key_for_file(path, st_stat)
    cache_file = cache_root / f"{key_hash}.npz"

    if cache_file.is_file():
        try:
            with np.load(str(cache_file), allow_pickle=False) as npz:
                meta = json.loads(str(npz["meta_json"]))
                meta["path"] = path
                has_fp = bool(npz["has_fp"])
                fp = npz["fp"].astype(np.float32) if has_fp else None
                rms = npz["rms"].astype(np.float32) if has_fp else None
                pcm_i16 = npz["pcm"] if (has_fp and "pcm" in npz) else None
                return meta, fp, rms, pcm_i16, True
        except Exception:
            pass

    wav_meta, wav_mono = _try_fast_native_wav_read(path, st_stat)
    if wav_meta is not None:
        meta = wav_meta
        fp, rms = extract_v6_fingerprint(wav_mono)
        pcm_i16 = _quantize_pcm_int16(wav_mono) if fp is not None else None
    else:
        cmd = [
            FFMPEG_BIN, "-hide_banner", "-nostats", "-nostdin", "-threads", "1",
            "-i", str(path),
            "-vn", "-ac", "2", "-ar", str(RAW_SR),
            "-f", "f32le", "pipe:1"
        ]
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, creationflags=WIN_NO_WINDOW)
        stderr_txt = proc.stderr.decode("utf-8", errors="replace") if proc.stderr else ""
        meta = probe_media_exact(path, st_stat, stderr_fallback=stderr_txt)

        fp, rms, pcm_i16 = None, None, None
        if proc.stdout and len(proc.stdout) >= RAW_SR * 8:
            meta["has_audio"] = True
            raw_f32 = np.frombuffer(proc.stdout, dtype=np.float32)
            n_pairs = len(raw_f32) // 2
            stereo_8k = raw_f32[:n_pairs * 2].reshape(-1, 2)
            if meta["duration"] <= 0.0:
                meta["duration"] = n_pairs / float(RAW_SR)
            clean_mono = prepare_clean_mono_8k(stereo_8k)
            fp, rms = extract_v6_fingerprint(clean_mono)
            pcm_i16 = _quantize_pcm_int16(clean_mono) if fp is not None else None

    try:
        cache_root.mkdir(parents=True, exist_ok=True)
        meta_ser = {k: v for k, v in meta.items() if k != "path"}
        if fp is not None and rms is not None and pcm_i16 is not None:
            np.savez_compressed(str(cache_file), meta_json=json.dumps(meta_ser), has_fp=True, fp=fp.astype(np.float16), rms=rms.astype(np.float16), pcm=pcm_i16)
        else:
            np.savez_compressed(str(cache_file), meta_json=json.dumps(meta_ser), has_fp=False)
    except Exception:
        pass

    return meta, fp, rms, pcm_i16, False


# ==============================================================================
# 3. CHI MUC TRACK AO (VIRTUAL TRACK RFFT) + KHOA PHA VONG GCC-PHAT 8000 HZ
# ==============================================================================
def refine_gcc_phat_circular(ref_pcm_i16, qry_pcm_i16, ref_rms250,
                             coarse_offset_sec: float, search_tol_sec: float = 0.22) -> tuple:
    if ref_pcm_i16 is None or qry_pcm_i16 is None:
        return coarse_offset_sec, 0.0, False

    n_ref = len(ref_pcm_i16)
    n_qry = len(qry_pcm_i16)
    off_samples = int(round(coarse_offset_sec * RAW_SR))

    ov_r_start = max(0, off_samples)
    ov_r_end = min(n_ref, off_samples + n_qry)
    ov_len = ov_r_end - ov_r_start
    if ov_len < int(1.0 * RAW_SR):
        return coarse_offset_sec, 0.0, False

    def _run_phat_on_window(win_r_s: int, win_len: int) -> tuple:
        win_q_s = win_r_s - off_samples
        tol_s = int(round(search_tol_sec * RAW_SR))
        r_pad_s = max(0, win_r_s - tol_s)
        r_pad_e = min(n_ref, win_r_s + win_len + tol_s)
        ref_seg = ref_pcm_i16[r_pad_s:r_pad_e].astype(np.float64)
        qry_seg = qry_pcm_i16[win_q_s:win_q_s + win_len].astype(np.float64)
        if len(ref_seg) < int(0.8 * RAW_SR) or len(qry_seg) < int(0.8 * RAW_SR):
            return coarse_offset_sec, 0.0

        ref_seg -= np.mean(ref_seg)
        qry_seg -= np.mean(qry_seg)
        if np.std(ref_seg) < 1e-4 or np.std(qry_seg) < 1e-4:
            return coarse_offset_sec, 0.0

        n_fft = next_fast_len(len(ref_seg) + len(qry_seg) + 2 * tol_s)
        r_spec = rfft(ref_seg, n=n_fft)
        q_spec = rfft(qry_seg, n=n_fft)
        freqs = np.fft.rfftfreq(n_fft, d=1.0 / RAW_SR)
        b_mask = (freqs >= 180.0) & (freqs <= 3800.0)
        if not np.any(b_mask):
            return coarse_offset_sec, 0.0

        cp = r_spec * np.conj(q_spec)
        mag = np.abs(cp)
        nf = float(np.percentile(mag[b_mask], 35)) + 1e-12
        phat = np.where(b_mask, cp / (np.power(mag, 0.78) + 0.15 * nf), 0.0)
        cc = irfft(phat, n=n_fft)

        exp_lag = win_r_s - r_pad_s
        lags = np.arange(exp_lag - tol_s, exp_lag + tol_s + 1, dtype=np.int64)
        search_cc = cc[lags % n_fft]

        pk_i = int(np.argmax(search_cc))
        pk_v = float(search_cc[pk_i])
        psr_z = (pk_v - float(np.mean(search_cc))) / (float(np.std(search_cc)) + 1e-12)

        exact_lag = float(lags[pk_i])
        if 0 < pk_i < len(search_cc) - 1:
            y0, y1, y2 = float(search_cc[pk_i - 1]), pk_v, float(search_cc[pk_i + 1])
            d = y0 - 2.0 * y1 + y2
            if abs(d) > 1e-12:
                exact_lag += float(np.clip(0.5 * (y0 - y2) / d, -1.0, 1.0))

        refined_samp = (r_pad_s + exact_lag) - win_q_s
        return float(refined_samp) / RAW_SR, psr_z

    # Uu tien cua so 16s giau giong noi nhat trong 60 giay dau cua vung giao nhau de khoa chuan dau clip
    win1_len = min(ov_len, int(16.0 * RAW_SR))
    early_cap = min(ov_r_end, ov_r_start + int(65.0 * RAW_SR))
    if (early_cap - ov_r_start) > win1_len and ref_rms250 is not None:
        rs = max(0, ov_r_start // FP_HOP)
        re_i = min(len(ref_rms250), early_cap // FP_HOP)
        wf = max(8, win1_len // FP_HOP)
        if re_i - rs > wf:
            loc = uniform_filter1d(ref_rms250[rs:re_i], size=wf)
            c_best = (rs + int(np.argmax(loc))) * FP_HOP
            w1_s = max(ov_r_start, min(early_cap - win1_len, c_best - win1_len // 2))
        else:
            w1_s = ov_r_start
    else:
        w1_s = ov_r_start

    off1, z1 = _run_phat_on_window(w1_s, win1_len)

    # Neu vung chong lap dai >= 28s, kiem tra them cua so thu 2 doc lap o nua sau de xac thuc cheo 100%
    if ov_len >= int(28.0 * RAW_SR) and z1 >= 5.0:
        w2_s = max(w1_s + int(10.0 * RAW_SR), ov_r_end - win1_len - int(2.0 * RAW_SR))
        w2_s = min(ov_r_end - win1_len, w2_s)
        if w2_s > w1_s + int(6.0 * RAW_SR):
            off2, z2 = _run_phat_on_window(w2_s, win1_len)
            dt_sec = (w2_s - w1_s) / float(RAW_SR)
            max_crystal_tol = 0.035 + 0.0003 * dt_sec
            if z2 >= 5.0 and abs(off2 - off1) <= max_crystal_tol:
                return off1, max(z1, z2) + 3.5, True

    return (off1 if z1 >= 5.5 else coarse_offset_sec), z1, False


class VirtualTrackIndex:
    # Gop toan bo clip cua 1 Track thanh 1 truc pho RFFT duy nhat de khong bao gio bo sot clip ngan
    GAP_SEC = 4.0

    def __init__(self, track_name: str, track_clips: list, max_qry_frames: int):
        self.track_name = track_name
        self.clips = [c for c in track_clips if c["fp"] is not None]
        self.spans = []  # [(v_start_f, v_end_f, clip_dict)]
        gap_f = int(self.GAP_SEC * FP_SR)

        pieces = []
        cur_f = 0
        for c in self.clips:
            l_c = c["fp"].shape[1]
            self.spans.append((cur_f, cur_f + l_c, c))
            pieces.append(c["fp"])
            pieces.append(np.zeros((4, gap_f), dtype=np.float32))
            cur_f += l_c + gap_f

        self.v_fp = np.hstack(pieces) if pieces else np.zeros((4, FP_SR), dtype=np.float32)
        self.n_len = self.v_fp.shape[1]
        self.fft_len = next_fast_len(self.n_len + max(FP_SR, max_qry_frames) - 1)
        self.ref_rfft = rfft(self.v_fp.astype(np.float64), n=self.fft_len, axis=1)
        self.ref_csum = np.concatenate(([0.0], np.cumsum(np.sum(self.v_fp.astype(np.float64) ** 2, axis=0))))
        active_frames = sum(e - s for s, e, _ in self.spans) or 1
        self.mean_pwr = self.ref_csum[-1] / float(active_frames)

    def _query_subwindow(self, sub_fp: np.ndarray, top_k: int = 3) -> list:
        l_len = sub_fp.shape[1]
        n_len = self.n_len
        if n_len < FP_SR or l_len < FP_SR:
            return []

        full_len = n_len + l_len - 1
        if full_len <= self.fft_len:
            q_rfft = rfft(sub_fp[:, ::-1].astype(np.float64), n=self.fft_len, axis=1)
            corr = irfft(np.sum(self.ref_rfft * q_rfft, axis=0), n=self.fft_len)[:full_len]
        else:
            f_len = next_fast_len(full_len)
            r_f = rfft(self.v_fp.astype(np.float64), n=f_len, axis=1)
            q_f = rfft(sub_fp[:, ::-1].astype(np.float64), n=f_len, axis=1)
            corr = irfft(np.sum(r_f * q_f, axis=0), n=f_len)[:full_len]

        offsets = np.arange(full_len) - (l_len - 1)
        m_s = np.maximum(0, offsets)
        m_e = np.minimum(n_len, offsets + l_len)
        c_s = np.maximum(0, -offsets)
        c_e = np.minimum(l_len, n_len - offsets)
        ov_len = m_e - m_s

        shorter = min(n_len, l_len)
        min_ov = max(int(1.2 * FP_SR), min(int(3.5 * FP_SR), shorter // 2))
        c_csum = np.concatenate(([0.0], np.cumsum(np.sum(sub_fp.astype(np.float64) ** 2, axis=0))))
        m_en = self.ref_csum[m_e] - self.ref_csum[m_s]
        c_en = c_csum[c_e] - c_csum[c_s]
        mean_c_pwr = c_csum[-1] / float(max(1, l_len))

        valid = (
            (ov_len >= min_ov)
            & (m_en >= 0.035 * self.mean_pwr * ov_len)
            & (c_en >= 0.035 * mean_c_pwr * ov_len)
        )
        if not np.any(valid):
            return []

        raw_ncc = np.clip(corr / np.sqrt(np.maximum(1e-12, m_en * c_en)), -1.0, 1.0)
        ref_ov = float(min(shorter, int(14.0 * FP_SR)))
        ov_w = np.sqrt(np.minimum(1.0, ov_len / max(1.0, ref_ov)))
        ncc = np.where(valid, raw_ncc * ov_w, -2.0)

        v_sc = ncc[valid]
        v_mean, v_std = float(np.mean(v_sc)), float(np.std(v_sc)) + 1e-9
        work = ncc.copy()
        guard = int(1.2 * FP_SR)
        out = []

        for _ in range(max(1, top_k)):
            bi = int(np.argmax(work))
            bv = float(work[bi])
            if bv <= -1.5:
                break
            cz = (bv - v_mean) / v_std
            rn = float(raw_ncc[bi])

            ref_i = float(bi)
            if 0 < bi < len(ncc) - 1 and valid[bi - 1] and valid[bi + 1]:
                y0, y1, y2 = float(ncc[bi - 1]), float(ncc[bi]), float(ncc[bi + 1])
                d = y0 - 2.0 * y1 + y2
                if abs(d) > 1e-12:
                    ref_i += float(np.clip(0.5 * (y0 - y2) / d, -1.0, 1.0))

            work[max(0, bi - guard):min(len(work), bi + guard + 1)] = -2.0
            nxt_v = float(np.max(work)) if np.any(work > -1.5) else 0.0
            pk_ratio = bv / max(1e-6, nxt_v) if nxt_v > 0 else 9.9
            v_off_f = float(offsets[bi]) + (ref_i - float(bi))
            out.append((v_off_f, cz, rn, pk_ratio))
        return out

    def match_query_clip(self, qry_clip: dict, z_threshold: float, top_k: int = 3) -> list:
        q_fp = qry_clip["fp"]
        if q_fp is None or not self.spans:
            return []

        q_frames = q_fp.shape[1]
        win_45_f = int(45.0 * FP_SR)

        # Neu clip dai > 75s, cat 3 cua so neo 45s de khong bi nhoe dinh do sai so thach anh tu nhien
        if q_frames > int(75.0 * FP_SR):
            sub_windows = []
            for frac in (0.08, 0.45, 0.80):
                sf = int(round(frac * (q_frames - win_45_f)))
                sub_windows.append((sf, q_fp[:, sf:sf + win_45_f]))
        else:
            sub_windows = [(0, q_fp)]

        verified_matches = {}  # u_clip_idx -> best_edge_dict
        for sub_sf, sub_mat in sub_windows:
            sub_len_f = sub_mat.shape[1]
            tau_sec = sub_sf / float(FP_SR)
            cands = self._query_subwindow(sub_mat, top_k=top_k)

            for v_off_f, cz, rn, pk_ratio in cands:
                # Tim clip u_m trong Virtual Track giao nhau nhieu nhat voi [v_off_f, v_off_f + sub_len_f]
                q_vs, q_ve = v_off_f, v_off_f + sub_len_f
                best_u, best_ov_f, best_u_vs = None, 0.0, 0
                for u_vs, u_ve, u_c in self.spans:
                    if u_c["idx"] == qry_clip["idx"]:
                        continue
                    ov_f = min(q_ve, float(u_ve)) - max(q_vs, float(u_vs))
                    if ov_f > best_ov_f:
                        best_ov_f = ov_f
                        best_u = u_c
                        best_u_vs = u_vs

                if best_u is None or best_ov_f < 1.1 * FP_SR:
                    continue

                coarse_u_to_q_sec = ((v_off_f - float(best_u_vs)) / float(FP_SR)) - tau_sec
                fine_off, phat_z, dual_locked = refine_gcc_phat_circular(
                    best_u.get("pcm_i16"), qry_clip.get("pcm_i16"),
                    best_u.get("rms"), coarse_u_to_q_sec
                )

                combined_z = cz + 0.45 * max(0.0, phat_z - 4.2)
                # Dieu kien khoa chat: Vua phai dat Z-Score pho, vua phai co dinh pha GCC-PHAT nhon
                passed = (
                    (combined_z >= z_threshold)
                    and (rn >= 0.12)
                    and (
                        dual_locked
                        or (phat_z >= 5.8 and cz >= z_threshold - 1.2)
                        or (cz >= z_threshold + 3.0 and pk_ratio >= 1.32 and phat_z >= 4.8)
                    )
                )
                if passed:
                    uidx = best_u["idx"]
                    prev = verified_matches.get(uidx)
                    if prev is None or combined_z > prev["z_score"]:
                        verified_matches[uidx] = {
                            "u": uidx,
                            "v": qry_clip["idx"],
                            "offset_sec": fine_off,
                            "z_score": combined_z,
                            "phat_z": phat_z,
                            "dual_locked": dual_locked,
                        }

        return list(verified_matches.values())


def solve_global_sync_graph_v6(clips: list, z_threshold: float,
                               accuracy_mode: str = "optimal",
                               is_flat_folder: bool = False,
                               progress_cb=None) -> None:

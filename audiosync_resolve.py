import os
import re
import sys
import time
import uuid
import json
import wave
import shutil
import socket
import zlib
import base64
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
# 1. CẤU HÌNH HỆ THỐNG & LÕI DSP THẾ HỆ MỚI (v5.0 TURBO GCC-PHAT & LIVE ETA)
# ==============================================================================
APP_VERSION = "v5.1 Turbo GCC-PHAT & ETA"
PREFS_FILE = Path.home() / ".audiosync_pro_v5_prefs.json"

RAW_SR = 8000
# Tầng 1 (Coarse Screening): STFT hop = 80 mẫu -> 100 Hz (10ms/bước, nhẹ gấp 5 lần bản cũ)
COARSE_NPERSEG = 128
COARSE_NOVERLAP = 48
COARSE_HOP = COARSE_NPERSEG - COARSE_NOVERLAP  # 80 mẫu
COARSE_SR = RAW_SR // COARSE_HOP               # 100 Hz

PPRO_TICKS_PER_SEC = 254016000000

VIDEO_EXTS = {".mp4", ".mov", ".mxf", ".mkv", ".avi", ".mts", ".m2ts"}
AUDIO_EXTS = {".wav", ".mp3", ".m4a", ".aac", ".flac", ".aif", ".aiff"}
MEDIA_EXTS = VIDEO_EXTS | AUDIO_EXTS

FP_CACHE_DIRNAME = ".audiosync_cache_v5"
LEGACY_DIRS = {"_DriftFixed_Audio", ".spectral_cache_v4", FP_CACHE_DIRNAME, ".git", "__pycache__", "build", "dist"}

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
    "23.976": (24, "TRUE", 24000.0 / 1001.0),
    "24":     (24, "FALSE", 24.0),
    "25":     (25, "FALSE", 25.0),
    "29.97":  (30, "TRUE", 30000.0 / 1001.0),
    "30":     (30, "FALSE", 30.0),
    "50":     (50, "FALSE", 50.0),
    "59.94":  (60, "TRUE", 60000.0 / 1001.0),
    "60":     (60, "FALSE", 60.0),
}

SEARCH_ACCURACY_CFG = {
    "fast":    {"anchor_mult": 2, "max_anchors": 8,  "top_k": 1, "time_mult": 0.55},
    "optimal": {"anchor_mult": 4, "max_anchors": 16, "top_k": 2, "time_mult": 1.00},
    "max":     {"anchor_mult": 7, "max_anchors": 28, "top_k": 3, "time_mult": 1.75},
}

ROLE_DEFS = {
    "MIXER": {
        "label": "Mixer / Soundboard",
        "short": "MIXER",
        "v_prio": None,
        "a_prio": 10,
        "v_color_res": None,
        "a_color_res": "Green",
        "v_color_ppro": None,
        "a_color_ppro": "Forest",
        "stroke": "#10B981",
        "fill": "#DCFCE7",
        "wave": "#34D399",
        "text": "#065F46",
        "badge": "#A7F3D0",
        "default_audio": "clean",
    },
    "LAV": {
        "label": "Mic cài áo / Wireless",
        "short": "MIC CÀI ÁO",
        "v_prio": None,
        "a_prio": 20,
        "v_color_res": None,
        "a_color_res": "Teal",
        "v_color_ppro": None,
        "a_color_ppro": "Caribbean",
        "stroke": "#14B8A6",
        "fill": "#CCFBF1",
        "wave": "#2DD4BF",
        "text": "#115E59",
        "badge": "#99F6E4",
        "default_audio": "clean",
    },
    "AMBIENT_REC": {
        "label": "Recorder / Boom",
        "short": "RECORDER",
        "v_prio": None,
        "a_prio": 30,
        "v_color_res": None,
        "a_color_res": "Purple",
        "v_color_ppro": None,
        "a_color_ppro": "Lavender",
        "stroke": "#A855F7",
        "fill": "#F3E8FF",
        "wave": "#C084FC",
        "text": "#6B21A8",
        "badge": "#E9D5FF",
        "default_audio": "clean",
    },
    "CAM_MAIN": {
        "label": "Máy chính (Cam A)",
        "short": "CAM CHÍNH",
        "v_prio": 10,
        "a_prio": 80,
        "v_color_res": "Blue",
        "a_color_res": "Tan",
        "v_color_ppro": "Cerulean",
        "a_color_ppro": "Tan",
        "stroke": "#3B82F6",
        "fill": "#DBEAFE",
        "wave": "#60A5FA",
        "text": "#1E40AF",
        "badge": "#BFDBFE",
        "default_audio": "mute",
    },
    "CAM_SUB": {
        "label": "Máy phụ (Cam B/C)",
        "short": "CAM PHỤ",
        "v_prio": 20,
        "a_prio": 85,
        "v_color_res": "Orange",
        "a_color_res": "Tan",
        "v_color_ppro": "Mango",
        "a_color_ppro": "Tan",
        "stroke": "#F97316",
        "fill": "#FFEDD5",
        "wave": "#FB923C",
        "text": "#9A3412",
        "badge": "#FED7AA",
        "default_audio": "mute",
    },
    "DRONE": {
        "label": "Flycam / B-Roll",
        "short": "FLYCAM",
        "v_prio": 30,
        "a_prio": 88,
        "v_color_res": "Yellow",
        "a_color_res": "Tan",
        "v_color_ppro": "Rose",
        "a_color_ppro": "Tan",
        "stroke": "#EC4899",
        "fill": "#FCE7F3",
        "wave": "#F472B6",
        "text": "#9D174D",
        "badge": "#FBCFE8",
        "default_audio": "strip",
    },
}

# ==============================================================================
# 2. TỰ ĐỘNG PHÁT HIỆN TRACK, SINGLE-PASS FFMPEG & BỘ NHỚ ĐỆM VÂN TAY .NPZ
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
    sig_str = f"v5|{path.resolve()}|{st_stat.st_size}|{st_stat.st_mtime_ns}"
    return hashlib.sha1(sig_str.encode("utf-8")).hexdigest()[:20]

def auto_discover_tracks(root_dir: Path) -> dict:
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
            key=lambda x: x.stat().st_mtime
        )
        if files:
            tracks[d.name] = files

    if tracks:
        return tracks

    flat_files = sorted(
        [f for f in root_dir.iterdir() if f.is_file() and f.suffix.lower() in MEDIA_EXTS],
        key=lambda x: x.stat().st_mtime
    )
    for fp in flat_files:
        is_aud = fp.suffix.lower() in AUDIO_EXTS
        m = re.match(r"^([A-Za-z]+)", fp.stem)
        prefix = m.group(1).upper() if m else ("AUDIO" if is_aud else "CAM")
        group_name = f"Audio_{prefix}" if is_aud else f"Cam_{prefix}"
        tracks.setdefault(group_name, []).append(fp)
    return tracks

def classify_device_folder(folder_name: str, has_video_files: bool) -> tuple:
    clean_ascii = strip_vn_accents(folder_name).lower()
    slug = re.sub(r"[^a-z0-9]+", "_", clean_ascii).strip("_")
    tokens = set(slug.split("_")) if slug else set()

    if not has_video_files:
        mixer_tokens = {"mixer", "mix", "soundboard", "board", "console", "line", "lineout", "pa", "foh", "banmix", "zoom"}
        mixer_phrases = ("ban_mix", "line_out", "line_in", "master_audio", "main_audio", "am_thanh_ban")
        if (tokens & mixer_tokens) or any(p in slug for p in mixer_phrases):
            return "MIXER", "clean"

        lav_tokens = {
            "lav", "lavalier", "caiao", "dji", "rode", "hollyland", "lark",
            "saramonic", "sennheiser", "wireless", "tx", "tx1", "tx2", "rx",
            "mc", "host", "speaker", "lapel", "bodypack", "interview"
        }
        lav_phrases = (
            "cai_ao", "khong_day", "chu_re", "co_dau", "phat_bieu",
            "mic_1", "mic_2", "mic_3", "mic_4", "mic_a", "mic_b"
        )
        ambient_hint = {"boom", "ambient", "ambience", "room", "crowd", "shotgun"}
        if (tokens & lav_tokens) or any(p in slug for p in lav_phrases) or ("mic" in tokens and not (tokens & ambient_hint)):
            return "LAV", "clean"
        return "AMBIENT_REC", "clean"

    drone_tokens = {"drone", "flycam", "mavic", "air3", "mini3", "mini4", "fpv", "inspire"}
    if tokens & drone_tokens:
        return "DRONE", "strip"

    clean_cam_tokens = {"clean", "xlr", "nomute", "giutieng"}
    clean_cam_phrases = ("clean_audio", "keep_audio", "khong_mute", "giu_tieng")
    cam_audio_state = "clean" if ((tokens & clean_cam_tokens) or any(p in slug for p in clean_cam_phrases)) else "mute"

    main_cam_tokens = {"cama", "cam1", "maya", "may1", "main", "primary", "wide", "chinh", "toan", "center"}
    main_cam_phrases = ("cam_a", "cam_01", "cam_1", "may_a", "may_01", "may_1", "may_chinh", "goc_toan", "goc_chinh", "a_cam")
    sub_explicit = (
        bool(tokens & {"camb", "camc", "camd", "cam2", "cam3", "cam4", "mayb", "mayc", "may2", "may3", "phu", "gimbal", "ronin", "close", "can"})
        or any(p in slug for p in ("cam_b", "cam_c", "cam_d", "cam_2", "cam_3", "cam_02", "cam_03", "may_b", "may_c", "may_2", "may_3", "may_phu", "goc_can"))
    )

    if not sub_explicit and ((tokens & main_cam_tokens) or any(p in slug for p in main_cam_phrases)):
        return "CAM_MAIN", cam_audio_state
    return "CAM_SUB", cam_audio_state

def make_waveform_thumb(rms_100, in_sec: float = 0.0, out_sec: float = None, n_bins: int = 96) -> list:
    if rms_100 is None or len(rms_100) == 0:
        return []
    s_idx = max(0, int(round(in_sec * COARSE_SR)))
    e_idx = len(rms_100) if out_sec is None else min(len(rms_100), max(s_idx + 1, int(round(out_sec * COARSE_SR))))
    sub = rms_100[s_idx:e_idx]
    if len(sub) == 0:
        return []
    if len(sub) <= n_bins:
        vals = sub.astype(np.float32)
    else:
        edges = np.linspace(0, len(sub), n_bins + 1, dtype=np.int64)
        vals = np.array(
            [float(np.max(sub[edges[i]:max(edges[i] + 1, edges[i + 1])])) for i in range(n_bins)],
            dtype=np.float32
        )
    p98 = float(np.percentile(vals, 98)) if len(vals) > 0 else 1.0
    if p98 <= 1e-6:
        return [0.08] * len(vals)
    norm = np.clip(vals / p98, 0.08, 1.0)
    return [round(float(x), 3) for x in norm]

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
                "path": path,
                "mtime": st_stat.st_mtime,
                "size_bytes": st_stat.st_size,
                "duration": n_frames / float(sr),
                "has_video": False,
                "has_audio": True,
                "width": 1920,
                "height": 1080,
                "fps": 0.0,
                "channels": n_ch,
                "sample_rate": sr,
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

            if n_ch > 1:
                valid_len = (len(pcm) // n_ch) * n_ch
                mono = np.mean(pcm[:valid_len].reshape(-1, n_ch), axis=1)
            else:
                mono = pcm

            if sr == RAW_SR:
                samples_8k = mono.astype(np.float32)
            elif sr % RAW_SR == 0:
                step = sr // RAW_SR
                trim = (len(mono) // step) * step
                samples_8k = np.mean(mono[:trim].reshape(-1, step), axis=1).astype(np.float32)
            else:
                target_len = int(round(len(mono) * (RAW_SR / float(sr))))
                if target_len < RAW_SR:
                    return meta, None
                x_old = np.linspace(0.0, 1.0, len(mono), endpoint=False)
                x_new = np.linspace(0.0, 1.0, target_len, endpoint=False)
                samples_8k = np.interp(x_new, x_old, mono).astype(np.float32)

            return meta, samples_8k
    except Exception:
        return None, None

def _parse_ffmpeg_stderr_meta(stderr_txt: str, path: Path, st_stat) -> dict:
    is_audio_ext = path.suffix.lower() in AUDIO_EXTS
    meta = {
        "path": path,
        "mtime": st_stat.st_mtime,
        "size_bytes": st_stat.st_size,
        "duration": 0.0,
        "has_video": False,
        "has_audio": False,
        "width": 1920,
        "height": 1080,
        "fps": 0.0,
        "channels": 2,
        "sample_rate": 48000,
    }
    m_dur = DUR_RE.search(stderr_txt)
    if m_dur:
        meta["duration"] = int(m_dur.group(1)) * 3600.0 + int(m_dur.group(2)) * 60.0 + float(m_dur.group(3))

    if not is_audio_ext:
        m_vid = VID_STREAM_RE.search(stderr_txt)
        if m_vid:
            meta["has_video"] = True
            meta["width"] = int(m_vid.group(1))
            meta["height"] = int(m_vid.group(2))
            tail = m_vid.group(3)
            m_fps = FPS_RE.search(tail) or TBR_RE.search(tail)
            if m_fps:
                fps_v = float(m_fps.group(1))
                if abs(fps_v - 23.98) < 0.02:
                    fps_v = 24000.0 / 1001.0
                elif abs(fps_v - 29.97) < 0.02:
                    fps_v = 30000.0 / 1001.0
                elif abs(fps_v - 59.94) < 0.02:
                    fps_v = 60000.0 / 1001.0
                meta["fps"] = fps_v

    m_aud = AUD_STREAM_RE.search(stderr_txt)
    if m_aud:
        meta["has_audio"] = True
        meta["sample_rate"] = int(m_aud.group(1))
        ch_desc = m_aud.group(2).strip().lower()
        if "mono" in ch_desc or ch_desc.startswith("1 "):
            meta["channels"] = 1
        elif "stereo" in ch_desc or ch_desc.startswith("2 "):
            meta["channels"] = 2
        elif "5.1" in ch_desc:
            meta["channels"] = 6
        else:
            m_c = re.match(r"(\d+)\s*channel", ch_desc)
            meta["channels"] = int(m_c.group(1)) if m_c else 2
    return meta

def probe_media_fallback(path: Path, st_stat) -> dict:
    info = {
        "path": path,
        "mtime": st_stat.st_mtime,
        "size_bytes": st_stat.st_size,
        "duration": 0.0,
        "has_video": False,
        "has_audio": False,
        "width": 1920,
        "height": 1080,
        "fps": 0.0,
        "channels": 2,
        "sample_rate": 48000,
    }
    cmd = [
        FFPROBE_BIN, "-v", "error",
        "-show_entries", "format=duration:stream=codec_type,width,height,r_frame_rate,channels,sample_rate,duration",
        "-of", "json", str(path)
    ]
    proc = subprocess.run(
        cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        text=True, encoding="utf-8", errors="replace",
        creationflags=WIN_NO_WINDOW
    )
    if proc.returncode != 0 or not proc.stdout.strip():
        return info

    data = json.loads(proc.stdout)
    fmt_dur = float(data.get("format", {}).get("duration") or 0.0)
    vid_dur, aud_dur = 0.0, 0.0
    is_audio_ext = path.suffix.lower() in AUDIO_EXTS

    for st in data.get("streams", []):
        ctype = st.get("codec_type")
        st_dur = float(st.get("duration") or 0.0)
        if ctype == "video" and not is_audio_ext and not info["has_video"]:
            info["has_video"] = True
            info["width"] = int(st.get("width") or 1920)
            info["height"] = int(st.get("height") or 1080)
            if st_dur > 0.0:
                vid_dur = st_dur
            r_fps = st.get("r_frame_rate", "0/1")
            if "/" in r_fps:
                n, d = r_fps.split("/", 1)
                if float(d) > 0:
                    info["fps"] = float(n) / float(d)
        elif ctype == "audio" and not info["has_audio"]:
            info["has_audio"] = True
            info["channels"] = max(1, int(st.get("channels") or 2))
            info["sample_rate"] = int(st.get("sample_rate") or 48000)
            if st_dur > 0.0:
                aud_dur = st_dur

    if info["has_video"] and vid_dur > 0.5:
        info["duration"] = min(vid_dur, aud_dur) if (info["has_audio"] and aud_dur > 0.5) else vid_dur
    elif aud_dur > 0.5:
        info["duration"] = aud_dur
    else:
        info["duration"] = fmt_dur
    return info

def compute_coarse_features_from_pcm(samples_8k: np.ndarray):
    if samples_8k is None or len(samples_8k) < RAW_SR:
        return None, None

    _, _, zxx = stft(
        samples_8k, fs=RAW_SR, nperseg=COARSE_NPERSEG, noverlap=COARSE_NOVERLAP,
        boundary="zeros", padded=True
    )
    mag = np.abs(zxx)
    if mag.shape[1] < COARSE_SR:
        return None, None

    bands = np.vstack([
        np.mean(mag[4:12, :], axis=0),
        np.mean(mag[12:34, :], axis=0),
        np.mean(mag[34:61, :], axis=0),
    ])

    p90 = np.percentile(bands, 90, axis=1, keepdims=True)
    scale = np.maximum(p90, np.max(bands, axis=1, keepdims=True) * 0.05) + 1e-7
    log_b = np.log1p((bands / scale) * 8.0)

    win_04s = max(3, int(0.4 * COARSE_SR))
    mod_zm = log_b - uniform_filter1d(log_b, size=win_04s, axis=1)

    att = np.pad(np.maximum(0.0, log_b[:, 1:] - log_b[:, :-1]), ((0, 0), (1, 0)), mode="edge")
    att_zm = att - uniform_filter1d(att, size=win_04s, axis=1)

    mod_std = np.std(mod_zm, axis=1, keepdims=True) + 1e-7
    att_std = np.std(att_zm, axis=1, keepdims=True) + 1e-7

    coarse_fp = (0.65 * (mod_zm / mod_std) + 0.85 * (att_zm / att_std)).astype(np.float32)
    rms_100 = np.mean(log_b, axis=0).astype(np.float32)
    return coarse_fp, rms_100

def _quantize_pcm_int16(samples_8k: np.ndarray):
    if samples_8k is None or len(samples_8k) == 0:
        return None
    pk = float(np.max(np.abs(samples_8k))) + 1e-9
    return np.clip((samples_8k / pk) * 32767.0, -32768, 32767).astype(np.int16)

def decode_and_fingerprint_v5(path: Path, cache_root: Path):
    st_stat = path.stat()
    key_hash = get_cache_key_for_file(path, st_stat)
    cache_file = cache_root / f"{key_hash}.npz"

    if cache_file.is_file():
        try:
            with np.load(str(cache_file), allow_pickle=False) as npz:
                meta = json.loads(str(npz["meta_json"]))
                meta["path"] = path
                has_fp = bool(npz["has_fp"])
                cfp = npz["cfp"].astype(np.float32) if has_fp else None
                rms = npz["rms"].astype(np.float32) if has_fp else None
                pcm_i16 = npz["pcm"] if (has_fp and "pcm" in npz) else None
                return meta, cfp, rms, pcm_i16, True
        except Exception:
            pass

    wav_meta, wav_pcm = _try_fast_native_wav_read(path, st_stat)
    if wav_meta is not None:
        meta = wav_meta
        cfp, rms = compute_coarse_features_from_pcm(wav_pcm)
        pcm_i16 = _quantize_pcm_int16(wav_pcm) if cfp is not None else None
    else:
        # Single-pass FFmpeg: lấy cả thông số Video/Audio (stderr) lẫn sóng âm 8kHz (stdout) trong 1 lần gọi!
        cmd = [
            FFMPEG_BIN, "-hide_banner", "-nostats", "-nostdin", "-threads", "1",
            "-i", str(path),
            "-vn", "-ac", "1", "-ar", str(RAW_SR),
            "-af", "highpass=f=180,lowpass=f=3800",
            "-f", "f32le", "pipe:1"
        ]
        proc = subprocess.run(
            cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            creationflags=WIN_NO_WINDOW
        )
        stderr_txt = proc.stderr.decode("utf-8", errors="replace") if proc.stderr else ""
        meta = _parse_ffmpeg_stderr_meta(stderr_txt, path, st_stat)

        if meta["duration"] <= 0.0:
            meta = probe_media_fallback(path, st_stat)

        cfp, rms, pcm_i16 = None, None, None
        if proc.stdout and len(proc.stdout) >= RAW_SR * 4:
            meta["has_audio"] = True
            samples_8k = np.frombuffer(proc.stdout, dtype=np.float32)
            if meta["duration"] <= 0.0:
                meta["duration"] = len(samples_8k) / float(RAW_SR)
            cfp, rms = compute_coarse_features_from_pcm(samples_8k)
            pcm_i16 = _quantize_pcm_int16(samples_8k) if cfp is not None else None

    try:
        cache_root.mkdir(parents=True, exist_ok=True)
        meta_ser = {k: v for k, v in meta.items() if k != "path"}
        if cfp is not None and rms is not None and pcm_i16 is not None:
            np.savez_compressed(
                str(cache_file),
                meta_json=json.dumps(meta_ser),
                has_fp=True,
                cfp=cfp.astype(np.float16),
                rms=rms.astype(np.float16),
                pcm=pcm_i16,
            )
        else:
            np.savez_compressed(
                str(cache_file),
                meta_json=json.dumps(meta_ser),
                has_fp=False,
            )
    except Exception:
        pass

    return meta, cfp, rms, pcm_i16, False

# ==============================================================================
# 3. THUẬT TOÁN 2 TẦNG: COARSE 100HZ RFFT -> FINE 8000HZ GCC-PHAT + CHRONOLOGY
# ==============================================================================
class CoarseSpectralIndex:
    def __init__(self, ref_cfp: np.ndarray, max_qry_len: int):
        self.ref_cfp = ref_cfp
        self.n_len = ref_cfp.shape[1]
        self.fft_len = next_fast_len(self.n_len + max(1, max_qry_len) - 1)
        self.ref_rfft = rfft(ref_cfp.astype(np.float64), n=self.fft_len, axis=1)
        self.ref_csum = np.concatenate(([0.0], np.cumsum(np.sum(ref_cfp.astype(np.float64) ** 2, axis=0))))
        self.mean_pwr = self.ref_csum[-1] / max(1, self.n_len)

    def find_top_candidates(self, qry_cfp: np.ndarray, top_k: int = 2) -> list:
        l_len = qry_cfp.shape[1]
        n_len = self.n_len
        if n_len < COARSE_SR or l_len < COARSE_SR:
            return []

        full_len = n_len + l_len - 1
        if full_len <= self.fft_len:
            q_rfft = rfft(qry_cfp[:, ::-1].astype(np.float64), n=self.fft_len, axis=1)
            corr_total = irfft(np.sum(self.ref_rfft * q_rfft, axis=0), n=self.fft_len)[:full_len]
        else:
            f_len = next_fast_len(full_len)
            r_f = rfft(self.ref_cfp.astype(np.float64), n=f_len, axis=1)
            q_f = rfft(qry_cfp[:, ::-1].astype(np.float64), n=f_len, axis=1)
            corr_total = irfft(np.sum(r_f * q_f, axis=0), n=f_len)[:full_len]

        offsets = np.arange(full_len) - (l_len - 1)
        m_s = np.maximum(0, offsets)
        m_e = np.minimum(n_len, offsets + l_len)
        c_s = np.maximum(0, -offsets)
        c_e = np.minimum(l_len, n_len - offsets)
        ov_len = m_e - m_s

        shorter = min(n_len, l_len)
        min_ov = max(int(1.2 * COARSE_SR), min(int(4.0 * COARSE_SR), shorter // 2))
        c_csum = np.concatenate(([0.0], np.cumsum(np.sum(qry_cfp.astype(np.float64) ** 2, axis=0))))
        m_energy = self.ref_csum[m_e] - self.ref_csum[m_s]
        c_energy = c_csum[c_e] - c_csum[c_s]
        mean_c_pwr = c_csum[-1] / max(1, l_len)

        valid = (
            (ov_len >= min_ov)
            & (m_energy >= 0.03 * self.mean_pwr * ov_len)
            & (c_energy >= 0.03 * mean_c_pwr * ov_len)
        )
        if not np.any(valid):
            return []

        denom = np.sqrt(np.maximum(1e-12, m_energy * c_energy))
        raw_ncc = np.clip(corr_total / denom, -1.0, 1.0)

        ref_ov = float(min(shorter, int(15.0 * COARSE_SR)))
        ov_weight = np.sqrt(np.minimum(1.0, ov_len / max(1.0, ref_ov)))
        ncc = np.where(valid, raw_ncc * ov_weight, -2.0)

        v_scores = ncc[valid]
        v_mean = float(np.mean(v_scores))
        v_std = float(np.std(v_scores)) + 1e-9

        work = ncc.copy()
        guard = int(1.0 * COARSE_SR)
        candidates = []

        for _ in range(max(1, top_k)):
            b_idx = int(np.argmax(work))
            b_val = float(work[b_idx])
            if b_val <= -1.5:
                break
            c_z = (b_val - v_mean) / v_std
            r_ncc = float(raw_ncc[b_idx])

            # Nội suy Parabol ở 100Hz
            ref_idx = float(b_idx)
            if 0 < b_idx < len(ncc) - 1 and valid[b_idx - 1] and valid[b_idx + 1]:
                y0, y1, y2 = float(ncc[b_idx - 1]), float(ncc[b_idx]), float(ncc[b_idx + 1])
                d = y0 - 2.0 * y1 + y2
                if abs(d) > 1e-12:
                    ref_idx += float(np.clip(0.5 * (y0 - y2) / d, -1.0, 1.0))

            # Xóa vùng lân cận ±1.0s để tìm đỉnh độc lập tiếp theo
            work[max(0, b_idx - guard):min(len(work), b_idx + guard + 1)] = -2.0
            next_best = float(np.max(work)) if np.any(work > -1.5) else 0.0
            pk_ratio = b_val / max(1e-6, next_best) if next_best > 0 else 9.9

            off_sec = (float(offsets[b_idx]) + (ref_idx - float(b_idx))) / COARSE_SR
            candidates.append((off_sec, c_z, r_ncc, pk_ratio))

        return candidates

def refine_gcc_phat_8khz(ref_pcm_i16, qry_pcm_i16, ref_rms100,
                         coarse_offset_sec: float, search_tol_sec: float = 0.25) -> tuple:
    if ref_pcm_i16 is None or qry_pcm_i16 is None:
        return coarse_offset_sec, 0.0

    n_ref = len(ref_pcm_i16)
    n_qry = len(qry_pcm_i16)
    off_samples = int(round(coarse_offset_sec * RAW_SR))

    ov_r_start = max(0, off_samples)
    ov_r_end = min(n_ref, off_samples + n_qry)
    ov_len = ov_r_end - ov_r_start
    if ov_len < int(1.2 * RAW_SR):
        return coarse_offset_sec, 0.0

    win_samples = min(ov_len, int(20.0 * RAW_SR))
    if ov_len > win_samples and ref_rms100 is not None:
        r100_s = max(0, int(ov_r_start // COARSE_HOP))
        r100_e = min(len(ref_rms100), int(ov_r_end // COARSE_HOP))
        w100 = max(10, int(win_samples // COARSE_HOP))
        if r100_e - r100_s > w100:
            local_en = uniform_filter1d(ref_rms100[r100_s:r100_e], size=w100)
            best_c100 = r100_s + int(np.argmax(local_en))
            center_sample = best_c100 * COARSE_HOP
            slice_r_s = max(ov_r_start, min(ov_r_end - win_samples, center_sample - win_samples // 2))
        else:
            slice_r_s = ov_r_start
    else:
        slice_r_s = ov_r_start

    slice_q_s = slice_r_s - off_samples
    tol_samples = int(round(search_tol_sec * RAW_SR))

    r_pad_s = max(0, slice_r_s - tol_samples)
    r_pad_e = min(n_ref, slice_r_s + win_samples + tol_samples)
    ref_seg = ref_pcm_i16[r_pad_s:r_pad_e].astype(np.float64)
    qry_seg = qry_pcm_i16[slice_q_s:slice_q_s + win_samples].astype(np.float64)

    if len(ref_seg) < RAW_SR or len(qry_seg) < RAW_SR:
        return coarse_offset_sec, 0.0

    ref_seg -= np.mean(ref_seg)
    qry_seg -= np.mean(qry_seg)

    n_fft = next_fast_len(len(ref_seg) + len(qry_seg) - 1)
    r_spec = rfft(ref_seg, n=n_fft)
    q_spec = rfft(qry_seg, n=n_fft)

    freqs = np.fft.rfftfreq(n_fft, d=1.0 / RAW_SR)
    band_mask = (freqs >= 180.0) & (freqs <= 3800.0)

    cross_power = r_spec * np.conj(q_spec)
    mag = np.abs(cross_power)
    if not np.any(band_mask):
        return coarse_offset_sec, 0.0

    noise_floor = float(np.percentile(mag[band_mask], 35)) + 1e-12
    phat_spec = np.where(band_mask, cross_power / (np.power(mag, 0.80) + 0.15 * noise_floor), 0.0)

    cc = irfft(phat_spec, n=n_fft)
    expected_lag = slice_r_s - r_pad_s
    min_lag = max(0, expected_lag - tol_samples)
    max_lag = min(len(ref_seg) - 1, expected_lag + tol_samples)
    if max_lag <= min_lag + 4:
        return coarse_offset_sec, 0.0

    search_cc = cc[min_lag:max_lag + 1]
    pk_rel = int(np.argmax(search_cc))
    pk_val = float(search_cc[pk_rel])
    psr_z = (pk_val - float(np.mean(search_cc))) / (float(np.std(search_cc)) + 1e-12)

    exact_rel = float(pk_rel)
    if 0 < pk_rel < len(search_cc) - 1:
        y0, y1, y2 = float(search_cc[pk_rel - 1]), pk_val, float(search_cc[pk_rel + 1])
        denom = y0 - 2.0 * y1 + y2
        if abs(denom) > 1e-12:
            exact_rel += float(np.clip(0.5 * (y0 - y2) / denom, -1.0, 1.0))

    if psr_z >= 5.2:
        refined_samples = (r_pad_s + min_lag + exact_rel) - slice_q_s
        return float(refined_samples) / RAW_SR, psr_z
    return coarse_offset_sec, psr_z

def match_pair_twostage(ref_idx: CoarseSpectralIndex, ref_clip: dict,
                        qry_clip: dict, z_threshold: float, top_k: int = 2) -> dict:
    cands = ref_idx.find_top_candidates(qry_clip["cfp"], top_k=top_k)
    if not cands:
        return {"synced": False, "offset_sec": 0.0, "z_score": 0.0}

    ref_rec_start = ref_clip["meta"]["mtime"] - ref_clip["meta"]["duration"]
    qry_rec_start = qry_clip["meta"]["mtime"] - qry_clip["meta"]["duration"]
    clock_diff = qry_rec_start - ref_rec_start

    best_res = None
    for rank_i, (c_off, c_z, r_ncc, pk_ratio) in enumerate(cands):
        fine_off, phat_z = refine_gcc_phat_8khz(
            ref_clip.get("pcm_i16"), qry_clip.get("pcm_i16"),
            ref_clip.get("rms"), c_off
        )
        # Điểm Z tổng hợp từ phổ đường bao 3 băng tần + độ nhọn pha GCC-PHAT
        combined_z = c_z + 0.42 * max(0.0, phat_z - 4.0)

        # Kiểm tra đồng hồ thực tế giữa 2 file (nếu lệch giờ quay quá 3 tiếng thì đòi hỏi điểm khớp thật cao)
        chrono_mismatch = abs(clock_diff - fine_off)
        eff_thresh = max(z_threshold, 11.5) if chrono_mismatch > 10800 else z_threshold

        is_valid = (
            (combined_z >= eff_thresh)
            and (r_ncc >= 0.10)
            and (phat_z >= 5.2 or (c_z >= eff_thresh + 2.5 and pk_ratio >= 1.25))
        )
        if is_valid:
            if best_res is None or combined_z > best_res["z_score"]:
                best_res = {
                    "synced": True,
                    "offset_sec": fine_off,
                    "z_score": combined_z,
                    "phat_z": phat_z,
                    "ncc": r_ncc,
                }

    if best_res is not None:
        return best_res
    return {"synced": False, "offset_sec": 0.0, "z_score": cands[0][1]}

def solve_graph_sync_v5(clips: list, z_threshold: float,
                        accuracy_mode: str = "optimal", progress_cb=None) -> None:
    audio_indices = [i for i, c in enumerate(clips) if c["cfp"] is not None]
    if not audio_indices:
        for c in clips:
            c["synced"] = False
        return

    acc_cfg = SEARCH_ACCURACY_CFG.get(accuracy_mode, SEARCH_ACCURACY_CFG["optimal"])
    sorted_by_len = sorted(
        audio_indices,
        key=lambda i: (0 if not clips[i]["meta"]["has_video"] else 1, -clips[i]["cfp"].shape[1])
    )
    parent_dsu = {i: i for i in audio_indices}
    deg = {i: 0 for i in audio_indices}

    def find_root(x):
        while parent_dsu[x] != x:
            parent_dsu[x] = parent_dsu[parent_dsu[x]]
            x = parent_dsu[x]
        return x

    def unite(a, b):
        ra, rb = find_root(a), find_root(b)
        if ra != rb:
            parent_dsu[rb] = ra

    n_tracks = max(1, len({clips[i]["track"] for i in audio_indices}))
    max_anchors = min(acc_cfg["max_anchors"], max(4, n_tracks * acc_cfg["anchor_mult"]))

    edges = []
    anchors_used = 0

    for pos_u, u in enumerate(sorted_by_len):
        if anchors_used >= max_anchors:
            break
        if len({find_root(i) for i in audio_indices}) <= 1:
            break
        if deg[u] > 0 and clips[u]["meta"]["duration"] < 90.0:
            continue

        candidates_v = [
            v for v in sorted_by_len[pos_u + 1:]
            if clips[v]["track"] != clips[u]["track"] and find_root(v) != find_root(u)
        ]
        if not candidates_v:
            continue

        anchors_used += 1
        if progress_cb:
            progress_cb(
                anchors_used / float(max_anchors),
                f"Khóa pha GCC-PHAT từ trục neo ({anchors_used}/{max_anchors}): {clips[u]['path'].name}"
            )

        max_q = max(clips[v]["cfp"].shape[1] for v in candidates_v)
        ref_idx = CoarseSpectralIndex(clips[u]["cfp"], max_q)

        for v in candidates_v:
            if find_root(v) == find_root(u):
                continue
            res = match_pair_twostage(
                ref_idx, clips[u], clips[v],
                z_threshold=z_threshold, top_k=acc_cfg["top_k"]
            )
            if res["synced"]:
                edges.append((res["z_score"], u, v, res["offset_sec"]))
                deg[u] += 1
                deg[v] += 1
                if res["z_score"] >= 10.5:
                    unite(u, v)

    edges.sort(key=lambda e: -e[0])
    dsu_mst = {i: i for i in audio_indices}

    def mst_find(x):
        while dsu_mst[x] != x:
            dsu_mst[x] = dsu_mst[dsu_mst[x]]
            x = dsu_mst[x]
        return x

    adj = {i: [] for i in audio_indices}
    for z_sc, u, v, off_uv in edges:
        ru, rv = mst_find(u), mst_find(v)
        if ru != rv:
            dsu_mst[rv] = ru
            adj[u].append((v, +off_uv, z_sc))
            adj[v].append((u, -off_uv, z_sc))

    visited = set()
    components = []
    primary_track = clips[sorted_by_len[0]]["track"]

    for start_node in sorted_by_len:
        if start_node in visited:
            continue
        comp = []
        q = deque([start_node])
        visited.add(start_node)
        clips[start_node]["rel_offset"] = 0.0
        clips[start_node]["z_score"] = 99.9
        clips[start_node]["is_master"] = True

        while q:
            curr = q.popleft()
            comp.append(curr)
            for nxt, d_off, edge_z in adj[curr]:
                if nxt not in visited:
                    visited.add(nxt)
                    clips[nxt]["rel_offset"] = clips[curr]["rel_offset"] + d_off
                    clips[nxt]["z_score"] = edge_z
                    clips[nxt]["is_master"] = False
                    q.append(nxt)
        components.append(comp)

    synced_comps = [
        comp for comp in components
        if len(comp) >= 2 or clips[comp[0]]["track"] == primary_track
    ]
    synced_comps.sort(key=lambda comp: min(clips[i]["meta"]["mtime"] - clips[i]["meta"]["duration"] for i in comp))

    scene_cursor = 0.0
    synced_set = set()
    for scene_idx, comp in enumerate(synced_comps, start=1):
        min_rel = min(clips[i]["rel_offset"] for i in comp)
        max_end = 0.0
        for i in comp:
            c = clips[i]
            c["synced"] = True
            c["scene"] = scene_idx
            c["timeline_sec"] = scene_cursor + (c["rel_offset"] - min_rel)
            max_end = max(max_end, c["timeline_sec"] + c["meta"]["duration"])
            synced_set.add(i)
        scene_cursor = max_end + 2.5

    for idx, c in enumerate(clips):
        if idx not in synced_set:
            c["synced"] = False
            c["timeline_sec"] = 0.0

# ==============================================================================
# 4. XẾP B-ROLL THEO GIỜ QUAY (SYNCAILA 3), GỘP 1 TRACK & XUẤT XML DUAL-NLE
# ==============================================================================
def estimate_chronological_broll_pos(u_clip: dict, synced_clips: list, max_timeline_sec: float):
    if not synced_clips:
        return None
    u_rec_start = u_clip["meta"]["mtime"] - u_clip["meta"]["duration"]

    same_cam = [
        c["timeline_sec"] - (c["meta"]["mtime"] - c["meta"]["duration"])
        for c in synced_clips if c["track"] == u_clip["track"]
    ]
    if same_cam:
        bias = float(np.median(same_cam))
    else:
        all_biases = [
            c["timeline_sec"] - (c["meta"]["mtime"] - c["meta"]["duration"])
            for c in synced_clips
        ]
        bias = float(np.median(all_biases))

    est_sec = u_rec_start + bias
    if -5.0 <= est_sec <= max_timeline_sec + 60.0:
        return max(0.0, est_sec)
    return None

def detect_best_fps_preset(fps_val: float) -> str:
    if fps_val <= 0:
        return "59.94"
    return min(FPS_PRESETS.keys(), key=lambda k: abs(fps_val - FPS_PRESETS[k][2]))

def path_to_fcp_url(path: Path, target_nle: str = "resolve") -> str:
    uri = path.resolve().as_uri()
    if uri.startswith("file:///"):
        uri = uri.replace("file:///", "file://localhost/", 1)
    if target_nle == "premiere":
        uri = re.sub(r"^file://localhost/([A-Za-z]):/", lambda m: f"file://localhost/{m.group(1)}%3a/", uri)
    return uri

def allocate_non_overlapping_lanes(clips: list) -> list:
    sorted_clips = sorted(clips, key=lambda c: (c["start_frame"], c["end_frame"]))
    lanes = []
    for clip in sorted_clips:
        placed = False
        for lane in lanes:
            if clip["start_frame"] >= lane[-1]["end_frame"]:
                lane.append(clip)
                placed = True
                break
        if not placed:
            lanes.append([clip])
    return lanes

def merge_single_track_no_overlap(clips: list, exact_fps: float) -> tuple:
    if not clips:
        return [], 0
    sorted_clips = sorted(
        clips,
        key=lambda c: (c["start_frame"], -float(c.get("z_score", 0.0)), -(c["end_frame"] - c["start_frame"]))
    )
    merged, trimmed_count = [], 0
    for raw_c in sorted_clips:
        c = dict(raw_c)
        if c["end_frame"] <= c["start_frame"]:
            continue
        if not merged:
            merged.append(c)
            continue
        prev = merged[-1]
        if c["start_frame"] >= prev["end_frame"]:
            merged.append(c)
            continue

        if c["start_frame"] > prev["start_frame"]:
            old_dur_f = max(1, prev["end_frame"] - prev["start_frame"])
            new_end_f = c["start_frame"]
            new_dur_f = new_end_f - prev["start_frame"]
            if new_dur_f >= 1:
                ratio = new_dur_f / float(old_dur_f)
                prev["end_frame"] = new_end_f
                prev["out_sec"] = prev["in_sec"] + (new_dur_f / exact_fps)
                wf = prev.get("wf_thumb") or []
                if len(wf) >= 4:
                    prev["wf_thumb"] = wf[:max(2, int(round(len(wf) * ratio)))]
                prev["trimmed_overlap"] = True
                trimmed_count += 1
                merged.append(c)
            else:
                merged[-1] = c
                trimmed_count += 1
        else:
            if c["end_frame"] <= prev["end_frame"]:
                trimmed_count += 1
                continue
            old_dur_f = max(1, c["end_frame"] - c["start_frame"])
            shift_f = prev["end_frame"] - c["start_frame"]
            if c["end_frame"] - prev["end_frame"] >= 1:
                c["start_frame"] = prev["end_frame"]
                c["in_sec"] = c["in_sec"] + (shift_f / exact_fps)
                wf = c.get("wf_thumb") or []
                if len(wf) >= 4:
                    drop_bins = min(len(wf) - 2, int(round(len(wf) * (shift_f / float(old_dur_f)))))
                    c["wf_thumb"] = wf[drop_bins:]
                c["trimmed_overlap"] = True
                trimmed_count += 1
                merged.append(c)
    return merged, trimmed_count

def build_fcp7_xml(output_xml: Path, seq_name: str, fps_key: str,
                   seq_width: int, seq_height: int,
                   video_tracks: list, audio_tracks: list,
                   total_frames: int, target_nle: str = "resolve"):
    is_ppro = (target_nle == "premiere")
    seq_tb, seq_ntsc, seq_exact_fps = FPS_PRESETS[fps_key]

    def add_rate(parent, tb: int, ntsc_flag: str):
        r = ET.SubElement(parent, "rate")
        ET.SubElement(r, "timebase").text = str(tb)
        ET.SubElement(r, "ntsc").text = ntsc_flag

    root = ET.Element("xmeml", version="4")
    seq_attrs = {"id": "sequence-1"}
    if is_ppro:
        seq_attrs["MZ.Sequence.AudioTimeDisplayFormat"] = "200"
        seq_attrs["MZ.Sequence.PreviewFrameSizeHeight"] = str(seq_height)
        seq_attrs["MZ.Sequence.PreviewFrameSizeWidth"] = str(seq_width)
    seq = ET.SubElement(root, "sequence", **seq_attrs)
    ET.SubElement(seq, "uuid").text = str(uuid.uuid4())
    ET.SubElement(seq, "duration").text = str(max(1, total_frames))
    add_rate(seq, seq_tb, seq_ntsc)
    ET.SubElement(seq, "name").text = seq_name

    media = ET.SubElement(seq, "media")
    tc = ET.SubElement(seq, "timecode")
    add_rate(tc, seq_tb, seq_ntsc)
    ET.SubElement(tc, "string").text = "00:00:00:00"
    ET.SubElement(tc, "frame").text = "0"
    ET.SubElement(tc, "displayformat").text = "NDF"

    file_registry, defined_files, link_groups, clip_post_meta = {}, set(), {}, []
    clip_counter = 1

    def get_file_ids(meta: dict):
        key = str(meta["path"].resolve())
        if key not in file_registry:
            idx = len(file_registry) + 1
            file_registry[key] = (f"file-{idx}", f"masterclip-{idx}")
        return file_registry[key]

    def get_clip_rate_info(meta: dict):
        c_key = detect_best_fps_preset(meta["fps"]) if (meta["has_video"] and meta.get("fps", 0.0) > 0) else fps_key
        c_tb, c_ntsc, c_exact = FPS_PRESETS[c_key]
        return c_key, c_tb, c_ntsc, c_exact

    def attach_file_node(clipitem_el, meta: dict, file_id: str, c_tb: int, c_ntsc: str, file_native_frames: int):
        if file_id in defined_files:
            ET.SubElement(clipitem_el, "file", id=file_id)
            return
        defined_files.add(file_id)
        f_el = ET.SubElement(clipitem_el, "file", id=file_id)
        ET.SubElement(f_el, "name").text = meta["path"].name
        ET.SubElement(f_el, "pathurl").text = path_to_fcp_url(meta["path"], target_nle)
        add_rate(f_el, c_tb, c_ntsc)
        ET.SubElement(f_el, "duration").text = str(max(1, file_native_frames))
        f_media = ET.SubElement(f_el, "media")
        if meta["has_video"]:
            v_el = ET.SubElement(f_media, "video")
            sc = ET.SubElement(v_el, "samplecharacteristics")
            add_rate(sc, c_tb, c_ntsc)
            ET.SubElement(sc, "width").text = str(meta["width"])
            ET.SubElement(sc, "height").text = str(meta["height"])
            ET.SubElement(sc, "anamorphic").text = "FALSE"
            ET.SubElement(sc, "pixelaspectratio").text = "square"
            ET.SubElement(sc, "fielddominance").text = "none"
        if meta["has_audio"]:
            a_el = ET.SubElement(f_media, "audio")
            sc = ET.SubElement(a_el, "samplecharacteristics")
            ET.SubElement(sc, "depth").text = "16" if is_ppro else "24"
            ET.SubElement(sc, "samplerate").text = str(meta["sample_rate"])
            ET.SubElement(a_el, "channelcount").text = str(meta["channels"])

    def create_clipitem(tr_el, c: dict, media_type: str, clip_enabled: bool, color_label: str, track_note: str,
                        xml_track_idx: int, xml_clip_idx: int, ppro_chan_type: str = None, audio_src_ch: int = None):
        nonlocal clip_counter
        meta = c["meta"]
        file_id, master_id = get_file_ids(meta)
        c_key, c_tb, c_ntsc, c_exact = get_clip_rate_info(meta)
        file_native_frames = max(1, int(round(meta["duration"] * c_exact)))

        st_seq_f = c["start_frame"]
        tl_seq_frames = max(1, c["end_frame"] - st_seq_f)
        clip_in_f = max(0, int(round(c["in_sec"] * c_exact)))

        if c_key == fps_key:
            clip_seg_f = min(tl_seq_frames, max(1, file_native_frames - clip_in_f))
            tl_seq_frames = clip_seg_f
        else:
            clip_seg_f = min(
                max(1, int(round((tl_seq_frames / seq_exact_fps) * c_exact))),
                max(1, file_native_frames - clip_in_f)
            )
            tl_seq_frames = max(1, int(round((clip_seg_f / c_exact) * seq_exact_fps)))

        clip_out_f = clip_in_f + clip_seg_f
        end_seq_f = st_seq_f + tl_seq_frames

        cid = f"clipitem-{clip_counter}"
        clip_counter += 1
        ci_attrs = {"id": cid}
        if is_ppro and ppro_chan_type:
            ci_attrs["premiereChannelType"] = ppro_chan_type

        ci = ET.SubElement(tr_el, "clipitem", **ci_attrs)
        ET.SubElement(ci, "masterclipid").text = master_id
        ET.SubElement(ci, "name").text = meta["path"].name
        ET.SubElement(ci, "enabled").text = "TRUE" if clip_enabled else "FALSE"
        ET.SubElement(ci, "duration").text = str(max(1, file_native_frames))
        add_rate(ci, c_tb, c_ntsc)
        ET.SubElement(ci, "start").text = str(st_seq_f)
        ET.SubElement(ci, "end").text = str(end_seq_f)
        ET.SubElement(ci, "in").text = str(clip_in_f)
        ET.SubElement(ci, "out").text = str(clip_out_f)

        if is_ppro:
            ET.SubElement(ci, "pproTicksIn").text = str(int(round((clip_in_f / c_exact) * PPRO_TICKS_PER_SEC)))
            ET.SubElement(ci, "pproTicksOut").text = str(int(round((clip_out_f / c_exact) * PPRO_TICKS_PER_SEC)))
            if media_type == "video":
                ET.SubElement(ci, "alphatype").text = "none"
                ET.SubElement(ci, "pixelaspectratio").text = "square"
                ET.SubElement(ci, "anamorphic").text = "FALSE"

        attach_file_node(ci, meta, file_id, c_tb, c_ntsc, file_native_frames)

        if media_type == "audio" and audio_src_ch is not None:
            st_el = ET.SubElement(ci, "sourcetrack")
            ET.SubElement(st_el, "mediatype").text = "audio"
            ET.SubElement(st_el, "trackindex").text = str(audio_src_ch)

        uid = c.get("seg_uid")
        if is_ppro and uid is not None:
            link_groups.setdefault(uid, []).append({
                "el": ci, "id": cid, "mediatype": media_type,
                "trackindex": xml_track_idx, "clipindex": xml_clip_idx,
            })
        clip_post_meta.append((ci, color_label, track_note))

    vid_sec = ET.SubElement(media, "video")
    v_fmt = ET.SubElement(vid_sec, "format")
    v_sc = ET.SubElement(v_fmt, "samplecharacteristics")
    add_rate(v_sc, seq_tb, seq_ntsc)
    ET.SubElement(v_sc, "width").text = str(seq_width)
    ET.SubElement(v_sc, "height").text = str(seq_height)
    ET.SubElement(v_sc, "anamorphic").text = "FALSE"
    ET.SubElement(v_sc, "pixelaspectratio").text = "square"
    ET.SubElement(v_sc, "fielddominance").text = "none"

    v_xml_track_idx = 0
    for tr_info in video_tracks:
        clips = tr_info.get("clips", [])
        if not clips:
            continue
        v_xml_track_idx += 1
        tr_el = ET.SubElement(vid_sec, "track")
        col = tr_info["color_ppro"] if is_ppro else tr_info["color_res"]
        for c_idx, c in enumerate(clips, start=1):
            create_clipitem(tr_el, c, "video", tr_info.get("clip_enabled", True), col, tr_info.get("track_name", ""), v_xml_track_idx, c_idx)
        ET.SubElement(tr_el, "enabled").text = "TRUE" if tr_info.get("track_enabled", True) else "FALSE"
        ET.SubElement(tr_el, "locked").text = "FALSE"
        if tr_info.get("track_name"):
            ET.SubElement(tr_el, "MZ.TrackName").text = tr_info["track_name"]

    aud_sec = ET.SubElement(media, "audio")
    if is_ppro:
        ET.SubElement(aud_sec, "numOutputChannels").text = "2"
    a_fmt = ET.SubElement(aud_sec, "format")
    a_sc = ET.SubElement(a_fmt, "samplecharacteristics")
    ET.SubElement(a_sc, "depth").text = "16" if is_ppro else "24"
    ET.SubElement(a_sc, "samplerate").text = "48000"

    if is_ppro:
        outs = ET.SubElement(aud_sec, "outputs")
        for ch_i in (1, 2):
            grp = ET.SubElement(outs, "group")
            ET.SubElement(grp, "index").text = str(ch_i)
            ET.SubElement(grp, "numchannels").text = "1"
            ET.SubElement(grp, "downmix").text = "0"
            ch_el = ET.SubElement(grp, "channel")
            ET.SubElement(ch_el, "index").text = str(ch_i)

    a_xml_track_idx = 0
    for tr_info in audio_tracks:
        clips = tr_info.get("clips", [])
        if not clips:
            continue
        col = tr_info["color_ppro"] if is_ppro else tr_info["color_res"]
        t_name = tr_info.get("track_name", "")
        t_en_str = "TRUE" if tr_info.get("track_enabled", True) else "FALSE"
        c_en = tr_info.get("clip_enabled", True)

        if not is_ppro:
            a_xml_track_idx += 1
            tr_el = ET.SubElement(aud_sec, "track")
            for c_idx, c in enumerate(clips, start=1):
                create_clipitem(tr_el, c, "audio", c_en, col, t_name, a_xml_track_idx, c_idx)
            ET.SubElement(tr_el, "enabled").text = t_en_str
            ET.SubElement(tr_el, "locked").text = "FALSE"
            if t_name:
                ET.SubElement(tr_el, "MZ.TrackName").text = t_name
        else:
            stereo_clips = [c for c in clips if int(c["meta"].get("channels") or 2) >= 2]
            mono_clips = [c for c in clips if int(c["meta"].get("channels") or 2) < 2]
            if stereo_clips:
                for exp_idx, out_ch in ((0, 1), (1, 2)):
                    a_xml_track_idx += 1
                    tr_el = ET.SubElement(aud_sec, "track", currentExplodedTrackIndex=str(exp_idx), totalExplodedTrackCount="2", premiereTrackType="Stereo")
                    for c_idx, c in enumerate(stereo_clips, start=1):
                        create_clipitem(tr_el, c, "audio", c_en, col, t_name, a_xml_track_idx, c_idx, "stereo", out_ch)
                    ET.SubElement(tr_el, "enabled").text = t_en_str
                    ET.SubElement(tr_el, "locked").text = "FALSE"
                    ET.SubElement(tr_el, "outputchannelindex").text = str(out_ch)
                    if t_name:
                        ET.SubElement(tr_el, "MZ.TrackName").text = t_name
            if mono_clips:
                a_xml_track_idx += 1
                tr_el = ET.SubElement(aud_sec, "track", premiereTrackType="Standard")
                mono_title = f"{t_name} (Mono)" if (stereo_clips and t_name) else t_name
                for c_idx, c in enumerate(mono_clips, start=1):
                    create_clipitem(tr_el, c, "audio", c_en, col, mono_title, a_xml_track_idx, c_idx, "mono", 1)
                ET.SubElement(tr_el, "enabled").text = t_en_str
                ET.SubElement(tr_el, "locked").text = "FALSE"
                ET.SubElement(tr_el, "outputchannelindex").text = "1"
                if mono_title:
                    ET.SubElement(tr_el, "MZ.TrackName").text = mono_title

    if is_ppro:
        for _uid, members in link_groups.items():
            if len(members) < 2:
                continue
            aud_count = sum(1 for m in members if m["mediatype"] == "audio")
            for m in members:
                for target in members:
                    lk = ET.SubElement(m["el"], "link")
                    ET.SubElement(lk, "linkclipref").text = target["id"]
                    ET.SubElement(lk, "mediatype").text = target["mediatype"]
                    ET.SubElement(lk, "trackindex").text = str(target["trackindex"])
                    ET.SubElement(lk, "clipindex").text = str(target["clipindex"])
                    if target["mediatype"] == "audio" and aud_count >= 2:
                        ET.SubElement(lk, "groupindex").text = "1"

    for ci_el, col_lbl, note_txt in clip_post_meta:
        if col_lbl:
            lbls = ET.SubElement(ci_el, "labels")
            ET.SubElement(lbls, "label2").text = col_lbl
        if note_txt:
            cmts = ET.SubElement(ci_el, "comments")
            ET.SubElement(cmts, "mastercomment1").text = note_txt

    raw_bytes = ET.tostring(root, encoding="utf-8")
    pretty = minidom.parseString(raw_bytes).toprettyxml(indent="  ", encoding="UTF-8").decode("utf-8")
    lines = pretty.splitlines()
    lines.insert(1, "<!DOCTYPE xmeml>")
    output_xml.write_text("\n".join(lines), encoding="utf-8")

# ==============================================================================
# 5. BỘ ƯỚC TÍNH THỜI GIAN THÔNG MINH (PRE-SYNC ETA & LIVE COUNTDOWN ENGINE)
# ==============================================================================
class AudioSyncBackend:
    def __init__(self):
        self.lock = threading.Lock()
        self.main_window = None
        self.project_dir = ""
        self.master_folder = AUTO_GRAPH_MASTER
        self.tracks_files = {}
        self.folder_configs = {}
        self.settings = {
            "nle": "both",
            "fps": "Auto",
            "track_layout": "single_track",
            "search_accuracy": "optimal",
            "broll_placement": "chronological",
            "scratch_mode": "mute_and_disable",
            "z_thresh": 7.5,
            "hw_decode_factor": 1.0,
            "hw_match_factor": 1.0,
        }
        self.is_running = False
        self.progress = 0.0
        self.status_text = "Sẵn sàng — Chọn thư mục quay để xem ngay ước tính thời gian Sync"
        self.eta_info = {
            "est_total_sec": 0.0,
            "est_label": "—",
            "breakdown": "Chọn thư mục quay để tính toán thời gian dựa trên dung lượng & số nhân CPU",
            "elapsed_sec": 0.0,
            "remaining_sec": 0.0,
            "remaining_label": "—",
            "speed_text": "",
            "cached_files": 0,
            "total_files": 0,
            "total_mb": 0.0,
        }
        self.log_lines = []
        self.last_result = None
        self.last_export_dir = ""
        self._load_prefs()

    def _load_prefs(self):
        if not PREFS_FILE.is_file():
            return
        try:
            data = json.loads(PREFS_FILE.read_text(encoding="utf-8"))
            for k in self.settings:
                if k in data:
                    self.settings[k] = data[k]
        except Exception:
            pass

    def _save_prefs(self):
        try:
            PREFS_FILE.write_text(json.dumps(self.settings, ensure_ascii=False, indent=2), encoding="utf-8")
        except Exception:
            pass

    def add_log(self, msg: str):
        with self.lock:
            self.log_lines.append(msg)

    def compute_pre_sync_estimate(self) -> dict:
        if not self.project_dir or not self.tracks_files:
            return self.eta_info

        proj = Path(self.project_dir)
        cache_root = proj / FP_CACHE_DIRNAME
        workers = min(12, max(4, os.cpu_count() or 4))
        eff_parallel = max(2.0, workers * 0.68)

        n_total = 0
        n_cached = 0
        total_bytes = 0
        raw_decode_work_sec = 0.0

        for t_name, flist in self.tracks_files.items():
            if t_name not in self.folder_configs:
                continue
            for fp in flist:
                try:
                    st = fp.stat()
                except Exception:
                    continue
                n_total += 1
                total_bytes += st.st_size
                size_mb = st.st_size / (1024.0 * 1024.0)
                k_hash = get_cache_key_for_file(fp, st)
                if (cache_root / f"{k_hash}.npz").is_file():
                    n_cached += 1
                    raw_decode_work_sec += 0.005
                elif fp.suffix.lower() == ".wav":
                    raw_decode_work_sec += 0.025 + size_mb * 0.0028
                else:
                    # Single-pass FFmpeg audio-only demux & decode (-vn)
                    raw_decode_work_sec += 0.14 + size_mb * 0.0042

        hw_dec = float(self.settings.get("hw_decode_factor", 1.0))
        hw_mat = float(self.settings.get("hw_match_factor", 1.0))
        acc_mult = SEARCH_ACCURACY_CFG.get(self.settings.get("search_accuracy", "optimal"), SEARCH_ACCURACY_CFG["optimal"])["time_mult"]

        est_decode_sec = max(0.05, (raw_decode_work_sec / eff_parallel) * hw_dec)
        n_tracks = max(1, len(self.folder_configs))
        if self.master_folder == AUTO_GRAPH_MASTER:
            est_anchors = min(16, max(2, n_tracks * 2))
            est_match_sec = max(0.08, (0.014 * n_total * min(4.0, est_anchors * 0.45)) * acc_mult * hw_mat)
        else:
            est_match_sec = max(0.06, (0.016 * n_total) * acc_mult * hw_mat)

        est_xml_sec = 0.12 + 0.002 * n_total
        est_total = est_decode_sec + est_match_sec + est_xml_sec
        total_mb = total_bytes / (1024.0 * 1024.0)
        size_disp = f"{total_mb / 1024.0:.2f} GB" if total_mb >= 1024.0 else f"{total_mb:.0f} MB"

        if n_total > 0 and n_cached == n_total:
            breakdown = f"⚡ Đã có Cache 100% ({n_cached}/{n_total} file • {size_disp}) • Khớp GCC-PHAT: ~{est_match_sec:.1f}s"
        else:
            cache_note = f" • Đã cache {n_cached}/{n_total}" if n_cached > 0 else ""
            breakdown = (
                f"Đọc & tách sóng ({workers} luồng): ~{est_decode_sec:.1f}s • "
                f"Khớp GCC-PHAT: ~{est_match_sec:.1f}s • Tổng {size_disp}{cache_note}"
            )

        info = {
            "est_total_sec": round(est_total, 2),
            "est_decode_sec": round(est_decode_sec, 2),
            "est_match_sec": round(est_match_sec, 2),
            "est_xml_sec": round(est_xml_sec, 2),
            "est_label": format_duration_vi(est_total),
            "breakdown": breakdown,
            "elapsed_sec": 0.0,
            "remaining_sec": round(est_total, 2),
            "remaining_label": format_duration_vi(est_total),
            "speed_text": f"{workers} luồng CPU sẵn sàng",
            "cached_files": n_cached,
            "total_files": n_total,
            "total_mb": round(total_mb, 1),
        }
        with self.lock:
            self.eta_info = info
        return info

    def compute_sorted_orders(self):
        scratch_mode = self.settings.get("scratch_mode", "mute_and_disable")
        master_name = self.master_folder

        vid_candidates = []
        for fname, cfg in self.folder_configs.items():
            if cfg["has_video"]:
                r_def = ROLE_DEFS[cfg["role"]]
                v_prio = r_def["v_prio"] if r_def["v_prio"] is not None else 25
                vid_candidates.append((v_prio, 0 if fname == master_name else 1, fname.lower(), fname))
        vid_candidates.sort()
        v_order = [x[3] for x in vid_candidates]

        aud_candidates = []
        for fname, cfg in self.folder_configs.items():
            a_state = cfg["audio_state"]
            if a_state == "strip" or (a_state == "mute" and scratch_mode == "strip_scratch"):
                continue
            r_def = ROLE_DEFS[cfg["role"]]
            eff_prio = 40 if (cfg["has_video"] and a_state == "clean") else (75 if (not cfg["has_video"] and a_state == "mute") else r_def["a_prio"])
            aud_candidates.append((eff_prio, 0 if fname == master_name else 1, fname.lower(), fname))
        aud_candidates.sort()
        a_order = [x[3] for x in aud_candidates]
        return v_order, a_order

    def apply_no_external_audio_guard(self):
        if not self.folder_configs:
            return
        has_audio_only = any(not cfg["has_video"] for cfg in self.folder_configs.values())
        if not has_audio_only:
            keep_name = self.master_folder if self.master_folder in self.folder_configs else None
            if not keep_name:
                v_ord, _ = self.compute_sorted_orders()
                keep_name = v_ord[0] if v_ord else next(iter(self.folder_configs.keys()))
            for fname, cfg in self.folder_configs.items():
                if cfg["role"] != "DRONE":
                    cfg["audio_state"] = "clean" if fname == keep_name else "mute"

    def serialize_project_state(self) -> dict:
        v_order, a_order = self.compute_sorted_orders()
        v_idx = {n: i + 1 for i, n in enumerate(v_order)}
        a_idx = {n: i + 1 for i, n in enumerate(a_order)}
        scratch_mode = self.settings.get("scratch_mode", "mute_and_disable")

        display_names = sorted(
            self.folder_configs.keys(),
            key=lambda n: (0 if not self.folder_configs[n]["has_video"] else 1, v_idx.get(n, 99), a_idx.get(n, 99), n.lower())
        )
        devices = []
        total_clips = 0
        for fname in display_names:
            cfg = self.folder_configs[fname]
            total_clips += cfg["count"]
            r_def = ROLE_DEFS[cfg["role"]]
            badges = []
            if fname in v_idx:
                badges.append(f"V{v_idx[fname]}")
            if fname in a_idx:
                at = f"A{a_idx[fname]}"
                if cfg["audio_state"] == "mute" and scratch_mode != "strip_scratch":
                    at += "•M"
                badges.append(at)
            devices.append({
                "folder": fname,
                "role": cfg["role"],
                "role_label": r_def["label"],
                "role_short": r_def["short"],
                "audio_state": cfg["audio_state"],
                "has_video": cfg["has_video"],
                "count": cfg["count"],
                "is_master": (fname == self.master_folder),
                "track_badge": " + ".join(badges) if badges else "Ẩn",
                "stroke": r_def["stroke"],
                "fill": r_def["fill"],
                "wave": r_def["wave"],
                "text": r_def["text"],
                "badge": r_def["badge"],
            })

        eta = self.compute_pre_sync_estimate()
        return {
            "project_dir": self.project_dir,
            "project_name": Path(self.project_dir).name if self.project_dir else "",
            "master_folder": self.master_folder,
            "folder_list": list(self.folder_configs.keys()),
            "devices": devices,
            "v_count": len(v_order),
            "a_count": len(a_order),
            "total_clips": total_clips,
            "settings": self.settings,
            "eta": eta,
            "can_open_export": bool(self.last_export_dir and Path(self.last_export_dir).is_dir()),
        }

    def browse_folder_dialog(self) -> str:
        if HAS_WEBVIEW and self.main_window is not None:
            try:
                dlg_type = getattr(webview.FileDialog, "FOLDER", None) if hasattr(webview, "FileDialog") else getattr(webview, "FOLDER_DIALOG", 20)
                res = self.main_window.create_file_dialog(dlg_type)
                if res:
                    chosen = res[0] if isinstance(res, (list, tuple)) else str(res)
                    if chosen:
                        return str(chosen)
                return ""
            except Exception:
                pass

        if sys.platform == "win32":
            ps_script = (
                "Add-Type -AssemblyName System.Windows.Forms; "
                "$f = New-Object System.Windows.Forms.FolderBrowserDialog; "
                "$f.Description = 'Chon thu muc buoi quay (chua cac folder may quay / ghi am hoac file media)'; "
                "$f.ShowNewFolderButton = $false; "
                "if ($f.ShowDialog() -eq 'OK') { [Console]::Out.Write($f.SelectedPath) }"
            )
            proc = subprocess.run(
                ["powershell", "-NoProfile", "-STA", "-Command", ps_script],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                text=True, encoding="utf-8", errors="replace",
                creationflags=WIN_NO_WINDOW
            )
            return proc.stdout.strip()
        return ""

    def load_project_path(self, folder_str: str) -> dict:
        p = Path(folder_str.strip().strip('"'))
        if p.is_file():
            p = p.parent
        if not p.is_dir():
            return {"ok": False, "error": f"Không tìm thấy thư mục: {folder_str}"}

        subdirs_here = [d for d in p.iterdir() if d.is_dir() and d.name not in LEGACY_DIRS and not d.name.startswith(".")]
        has_sub_media = any(any(f.is_file() and f.suffix.lower() in MEDIA_EXTS for f in sd.rglob("*")) for sd in subdirs_here)
        if not has_sub_media and p.parent.is_dir():
            parent_siblings = [
                d for d in p.parent.iterdir()
                if d.is_dir() and d.name not in LEGACY_DIRS and not d.name.startswith(".")
                and any(f.is_file() and f.suffix.lower() in MEDIA_EXTS for f in d.iterdir())
            ]
            if len(parent_siblings) >= 2 and p in parent_siblings:
                p = p.parent

        discovered = auto_discover_tracks(p)
        if not discovered:
            return {
                "ok": False,
                "error": "Không tìm thấy file Video (.MP4, .MOV, .MXF...) hay Audio (.WAV, .MP3...) nào trong thư mục này."
            }

        self.project_dir = str(p)
        self.tracks_files = discovered
        self.folder_configs.clear()
        for t_name, files in discovered.items():
            has_vid = any(f.suffix.lower() in VIDEO_EXTS for f in files)
            role, a_state = classify_device_folder(t_name, has_vid)
            self.folder_configs[t_name] = {
                "role": role,
                "audio_state": a_state,
                "has_video": has_vid,
                "count": len(files),
            }

        self.master_folder = AUTO_GRAPH_MASTER
        self.apply_no_external_audio_guard()
        self.last_result = None

        st_serialized = self.serialize_project_state()
        est_lbl = st_serialized["eta"]["est_label"]
        total_f = st_serialized["total_clips"]
        with self.lock:
            self.progress = 0.0
            self.status_text = f"Đã nạp '{p.name}' ({total_f} file) — Ước tính thời gian Sync: {est_lbl}"
        self.add_log(f"Đã nạp dự án: {p} ({len(self.folder_configs)} track, {total_f} file) | Dự kiến Sync: {est_lbl}")
        return {"ok": True, "state": st_serialized}

    def start_sync_job(self, blocking: bool = False) -> dict:
        if self.is_running:
            return {"ok": False, "error": "Đang chạy phân tích sóng âm, vui lòng đợi..."}
        if not self.project_dir or not Path(self.project_dir).is_dir() or not self.folder_configs:
            return {"ok": False, "need_folder": True, "error": "Chưa chọn thư mục buổi quay."}

        self._save_prefs()
        eta = self.compute_pre_sync_estimate()
        with self.lock:
            self.is_running = True
            self.progress = 0.02
            self.status_text = f"Đang khởi động động cơ GCC-PHAT (Dự kiến: {eta['est_label']})..."
            self.log_lines.clear()
            self.last_result = None

        if blocking:
            self._worker_sync()
            return {"ok": self.last_result is not None, "result": self.last_result}

        threading.Thread(target=self._worker_sync, daemon=True).start()
        return {"ok": True}

    def _update_live_eta(self, pct: float, status_msg: str, t0: float,
                         phase: str, phase_frac: float, init_eta: dict,
                         done_files: int = 0):
        elapsed = max(0.001, time.perf_counter() - t0)
        est_dec = max(0.05, float(init_eta.get("est_decode_sec", 1.0)))
        est_mat = max(0.05, float(init_eta.get("est_match_sec", 0.5)))
        est_xml = max(0.05, float(init_eta.get("est_xml_sec", 0.15)))

        if phase == "decode":
            # Pha trộn mượt Bayesian giữa dự đoán phần cứng ban đầu và tốc độ đọc thực tế
            prior_w = 0.22
            dyn_dec_total = (prior_w * est_dec + elapsed) / (prior_w + max(0.01, phase_frac))
            rem = max(0.1, (dyn_dec_total - elapsed) + est_mat + est_xml)
            spd = f"{done_files / elapsed:.1f} file/giây" if done_files > 0 else "Đang nạp luồng..."
        elif phase == "match":
            rem_mat = est_mat * max(0.0, 1.0 - phase_frac)
            rem = max(0.1, rem_mat + est_xml)
            spd = "Khóa pha GCC-PHAT 8kHz"
        else:
            rem = 0.1
            spd = "Đang ghi FCP7 XML"

        with self.lock:
            self.progress = max(0.0, min(1.0, float(pct)))
            self.status_text = status_msg
            self.eta_info["elapsed_sec"] = round(elapsed, 1)
            self.eta_info["remaining_sec"] = round(rem, 1)
            self.eta_info["remaining_label"] = f"Còn {format_duration_vi(rem)}"
            self.eta_info["speed_text"] = spd

    def _worker_sync(self):
        t_job_start = time.perf_counter()
        init_eta = dict(self.eta_info)
        try:
            proj = Path(self.project_dir)
            master_choice = self.master_folder
            nle_mode = self.settings.get("nle", "both")
            single_track_mode = (self.settings.get("track_layout", "single_track") == "single_track")
            accuracy_mode = self.settings.get("search_accuracy", "optimal")
            broll_mode = self.settings.get("broll_placement", "chronological")
            scratch_mode = self.settings.get("scratch_mode", "mute_and_disable")
            z_th = float(self.settings.get("z_thresh", 7.5))
            fps_choice = self.settings.get("fps", "Auto")

            tracks_files = {k: v for k, v in self.tracks_files.items() if k in self.folder_configs and v}
            all_entries = [(t_name, fp) for t_name, flist in tracks_files.items() for fp in flist]
            total = len(all_entries)
            if total == 0:
                raise RuntimeError("Không có file media hợp lệ để phân tích.")

            cache_root = proj / FP_CACHE_DIRNAME
            self.add_log(
                f"=== BẮT ĐẦU SYNC v5.0 ({total} file) | Dự kiến: {init_eta.get('est_label')} | Chế độ dò: {accuracy_mode} ==="
            )

            # --- GIAI ĐOẠN 1: GIẢI MÃ SINGLE-PASS ĐA LUỒNG ---
            t_dec0 = time.perf_counter()
            clips_list = [None] * total
            done = 0
            cache_hits = 0

            def process_one(idx_item):
                idx, (t_name, fp) = idx_item
                m, cfp, rms_e, pcm_i16, hit = decode_and_fingerprint_v5(fp, cache_root)
                return idx, t_name, fp, m, cfp, rms_e, pcm_i16, hit

            workers = min(12, max(4, os.cpu_count() or 4))
            with ThreadPoolExecutor(max_workers=workers) as ex:
                futures = [ex.submit(process_one, (i, item)) for i, item in enumerate(all_entries)]
                for fut in as_completed(futures):
                    idx, t_name, fp, m, cfp, rms_e, pcm_i16, hit = fut.result()
                    if hit:
                        cache_hits += 1
                    clips_list[idx] = {
                        "track": t_name,
                        "path": fp,
                        "meta": m,
                        "cfp": cfp,
                        "rms": rms_e,
                        "pcm_i16": pcm_i16,
                    }
                    done += 1
                    tag_c = " [Cache]" if hit else ""
                    self._update_live_eta(
                        (done / total) * 0.58,
                        f"Đọc & tách sóng ({done}/{total}){tag_c}: {fp.name}",
                        t_job_start, "decode", done / float(total), init_eta, done_files=done
                    )

            actual_dec_sec = time.perf_counter() - t_dec0
            if cache_hits > 0:
                self.add_log(f"  [Cache .npz] Nạp tức thì {cache_hits}/{total} file trong {actual_dec_sec:.2f}s.")
            else:
                self.add_log(f"  [Giải mã Single-Pass] Xong {total} file trong {actual_dec_sec:.2f}s.")

            pre_cursor_by_track = {k: 0.0 for k in tracks_files}
            for c in clips_list:
                t_n = c["track"]
                c["pre_start_sec"] = pre_cursor_by_track[t_n]
                pre_cursor_by_track[t_n] += max(0.5, c["meta"]["duration"]) + 1.5

            first_vid = next((c["meta"] for c in clips_list if c["meta"]["has_video"]), None)
            fps_key = detect_best_fps_preset(first_vid["fps"] if first_vid else 59.94) if fps_choice == "Auto" else fps_choice
            _, _, exact_fps = FPS_PRESETS[fps_key]
            seq_w = first_vid["width"] if first_vid else 3840
            seq_h = first_vid["height"] if first_vid else 2160

            # --- GIAI ĐOẠN 2: ĐỐI CHIẾU COARSE 100HZ + KHÓA PHA GCC-PHAT 8KHZ ---
            t_mat0 = time.perf_counter()
            acc_cfg = SEARCH_ACCURACY_CFG.get(accuracy_mode, SEARCH_ACCURACY_CFG["optimal"])

            if master_choice == AUTO_GRAPH_MASTER or master_choice not in tracks_files:
                solve_graph_sync_v5(
                    clips_list,
                    z_threshold=z_th,
                    accuracy_mode=accuracy_mode,
                    progress_cb=lambda frac, msg: self._update_live_eta(
                        0.58 + frac * 0.34, msg, t_job_start, "match", frac, init_eta
                    ),
                )
            else:
                master_clips = [c for c in clips_list if c["track"] == master_choice]
                cfp_pieces, rms_pieces, pcm_pieces = [], [], []
                cursor_100 = 0
                gap_100 = int(2.0 * COARSE_SR)
                gap_8k = int(2.0 * RAW_SR)

                for mc in master_clips:
                    m_cfp = mc["cfp"]
                    seg_100 = m_cfp.shape[1] if m_cfp is not None else max(1, int(round(mc["meta"]["duration"] * COARSE_SR)))
                    seg_8k = len(mc["pcm_i16"]) if mc["pcm_i16"] is not None else seg_100 * COARSE_HOP
                    mc["synced"] = True
                    mc["timeline_sec"] = cursor_100 / float(COARSE_SR)
                    mc["z_score"] = 99.9
                    mc["is_master"] = True

                    cfp_pieces.append(m_cfp if m_cfp is not None else np.zeros((3, seg_100), dtype=np.float32))
                    cfp_pieces.append(np.zeros((3, gap_100), dtype=np.float32))
                    rms_pieces.append(mc["rms"] if mc["rms"] is not None else np.zeros(seg_100, dtype=np.float32))
                    rms_pieces.append(np.zeros(gap_100, dtype=np.float32))
                    pcm_pieces.append(mc["pcm_i16"] if mc["pcm_i16"] is not None else np.zeros(seg_8k, dtype=np.int16))
                    pcm_pieces.append(np.zeros(gap_8k, dtype=np.int16))
                    cursor_100 += seg_100 + gap_100

                master_virtual = {
                    "cfp": np.hstack(cfp_pieces),
                    "rms": np.concatenate(rms_pieces),
                    "pcm_i16": np.concatenate(pcm_pieces),
                    "meta": {"mtime": master_clips[0]["meta"]["mtime"], "duration": cursor_100 / float(COARSE_SR)},
                }
                slave_clips = [c for c in clips_list if c["track"] != master_choice]
                max_q = max((c["cfp"].shape[1] for c in slave_clips if c["cfp"] is not None), default=COARSE_SR)
                ref_idx = CoarseSpectralIndex(master_virtual["cfp"], max_q)

                for s_i, sc in enumerate(slave_clips, start=1):
                    frac = s_i / float(max(1, len(slave_clips)))
                    self._update_live_eta(
                        0.58 + frac * 0.34,
                        f"Khóa pha GCC-PHAT ({s_i}/{len(slave_clips)}): {sc['path'].name}",
                        t_job_start, "match", frac, init_eta
                    )
                    if sc["cfp"] is None:
                        sc["synced"] = False
                    else:
                        res = match_pair_twostage(ref_idx, master_virtual, sc, z_th, top_k=acc_cfg["top_k"])
                        sc["synced"] = res["synced"]
                        sc["timeline_sec"] = res["offset_sec"] if res["synced"] else 0.0
                        sc["z_score"] = res["z_score"]
                        sc["is_master"] = False

                synced_offsets = [c["timeline_sec"] for c in clips_list if c.get("synced")]
                min_off = min(synced_offsets) if synced_offsets else 0.0
                if min_off < 0:
                    for c in clips_list:
                        if c.get("synced"):
                            c["timeline_sec"] -= min_off

            actual_mat_sec = time.perf_counter() - t_mat0
            self.add_log(f"  [Đối chiếu 100Hz + GCC-PHAT 8kHz] Xong trong {actual_mat_sec:.2f}s.")

            # Tự học tốc độ phần cứng máy tính cho các lần ước tính sau (khi không dùng 100% cache)
            if cache_hits < total * 0.5 and float(init_eta.get("est_decode_sec", 0)) > 0.15:
                raw_pred_dec = float(init_eta["est_decode_sec"]) / max(0.2, float(self.settings.get("hw_decode_factor", 1.0)))
                learned_dec = np.clip(actual_dec_sec / max(0.05, raw_pred_dec), 0.25, 4.0)
                self.settings["hw_decode_factor"] = round(0.65 * float(self.settings.get("hw_decode_factor", 1.0)) + 0.35 * float(learned_dec), 3)
            if float(init_eta.get("est_match_sec", 0)) > 0.08:
                raw_pred_mat = float(init_eta["est_match_sec"]) / max(0.2, float(self.settings.get("hw_match_factor", 1.0)))
                learned_mat = np.clip(actual_mat_sec / max(0.02, raw_pred_mat), 0.25, 4.0)
                self.settings["hw_match_factor"] = round(0.65 * float(self.settings.get("hw_match_factor", 1.0)) + 0.35 * float(learned_mat), 3)
            self._save_prefs()

            # --- GIAI ĐOẠN 3: XẾP TIMELINE 1 MÁY = 1 TRACK & XUẤT FCP7 XML ---
            self._update_live_eta(0.95, "Đang đóng gói Timeline XML cho DaVinci Resolve & Premiere...", t_job_start, "export", 1.0, init_eta)

            synced_clips_all = [c for c in clips_list if c.get("synced")]
            max_synced_sec = max((c["timeline_sec"] + c["meta"]["duration"] for c in synced_clips_all), default=0.0)

            synced_by_track = {k: [] for k in tracks_files}
            tail_unsynced_by_track = {k: [] for k in tracks_files}
            report_rows = []
            synced_clip_count = 0
            chrono_broll_count = 0
            unsynced_tail_count = 0

            for c in clips_list:
                t_name = c["track"]
                cf = c["path"]
                if c.get("synced"):
                    synced_clip_count += 1
                    tag_z = "NEO GỐC" if c.get("is_master") else f"Z={c.get('z_score', 0.0):.1f}"
                    self.add_log(f"  [KHỚP SÓNG] {t_name}/{cf.name} -> {c['timeline_sec']:+.3f}s ({tag_z})")
                    synced_by_track[t_name].append(c)
                    report_rows.append({
                        "track": t_name, "file": cf.name, "status": "synced",
                        "timeline_sec": round(float(c["timeline_sec"]), 4),
                        "z_score": round(float(c.get("z_score", 0.0)), 2),
                    })
                else:
                    # B-Roll không tiếng / chưa khớp: Thử đặt theo đồng hồ giờ quay (Syncaila 3) nếu được bật!
                    chrono_sec = estimate_chronological_broll_pos(c, synced_clips_all, max_synced_sec) if broll_mode == "chronological" else None
                    if chrono_sec is not None:
                        chrono_broll_count += 1
                        c["timeline_sec"] = chrono_sec
                        c["is_chrono_broll"] = True
                        c["z_score"] = 0.1
                        synced_by_track[t_name].append(c)
                        self.add_log(f"  [B-ROLL GIỜ QUAY] {t_name}/{cf.name} -> Đặt tại {chrono_sec:+.2f}s theo đồng hồ máy")
                        report_rows.append({
                            "track": t_name, "file": cf.name, "status": "chronological_broll",
                            "timeline_sec": round(float(chrono_sec), 3),
                        })
                    else:
                        unsynced_tail_count += 1
                        tail_unsynced_by_track[t_name].append(c)
                        self.add_log(f"  [B-ROLL CUỐI TRACK] {t_name}/{cf.name} -> Đưa về cuối track {t_name}")
                        report_rows.append({"track": t_name, "file": cf.name, "status": "tail_unsynced"})

            seg_uid_counter = 0
            def next_seg_uid():
                nonlocal seg_uid_counter
                seg_uid_counter += 1
                return seg_uid_counter

            lanes_by_folder = {}
            max_synced_frame = 0
            total_trimmed = 0

            for t_name in tracks_files.keys():
                frame_clips = []
                for c in synced_by_track.get(t_name, []):
                    st_f = max(0, int(round(c["timeline_sec"] * exact_fps)))
                    seq_dur_f = max(1, int(round(c["meta"]["duration"] * exact_fps)))
                    end_f = st_f + seq_dur_f
                    max_synced_frame = max(max_synced_frame, end_f)
                    pre_s = c.get("pre_start_sec", 0.0)
                    frame_clips.append({
                        "seg_uid": next_seg_uid(),
                        "meta": c["meta"],
                        "start_frame": st_f,
                        "end_frame": end_f,
                        "in_sec": 0.0,
                        "out_sec": c["meta"]["duration"],
                        "pre_start_sec": pre_s,
                        "pre_end_sec": pre_s + c["meta"]["duration"],
                        "z_score": c.get("z_score", 0.0),
                        "is_master": c.get("is_master", False),
                        "is_chrono_broll": c.get("is_chrono_broll", False),
                        "is_unsynced": False,
                        "wf_thumb": make_waveform_thumb(c["rms"], 0.0, c["meta"]["duration"]),
                    })

                if single_track_mode:
                    single_lane, trim_cnt = merge_single_track_no_overlap(frame_clips, exact_fps)
                    total_trimmed += trim_cnt
                    lanes_by_folder[t_name] = [single_lane] if single_lane else []
                else:
                    lanes_by_folder[t_name] = allocate_non_overlapping_lanes(frame_clips)

            v_order, a_order = self.compute_sorted_orders()
            unsynced_all = [u for fname in tracks_files.keys() for u in tail_unsynced_by_track.get(fname, [])]
            unsynced_zone_start_frame = None
            tail_cursor = max_synced_frame + int(round(8.0 * exact_fps))

            if single_track_mode and unsynced_all:
                unsynced_zone_start_frame = max_synced_frame + int(round(4.0 * exact_fps))
                ordered_tail = v_order + [f for f in tracks_files.keys() if f not in v_order]
                for fname in ordered_tail:
                    u_list = tail_unsynced_by_track.get(fname, [])
                    if not u_list:
                        continue
                    if not lanes_by_folder.get(fname):
                        lanes_by_folder[fname] = [[]]
                    target_lane = lanes_by_folder[fname][0]
                    for u in u_list:
                        seq_dur_f = max(1, int(round(u["meta"]["duration"] * exact_fps)))
                        pre_s = u.get("pre_start_sec", 0.0)
                        st_tail = max(tail_cursor, (target_lane[-1]["end_frame"] + int(round(1.0 * exact_fps))) if target_lane else tail_cursor)
                        target_lane.append({
                            "seg_uid": next_seg_uid(),
                            "meta": u["meta"],
                            "start_frame": st_tail,
                            "end_frame": st_tail + seq_dur_f,
                            "in_sec": 0.0,
                            "out_sec": u["meta"]["duration"],
                            "pre_start_sec": pre_s,
                            "pre_end_sec": pre_s + u["meta"]["duration"],
                            "is_unsynced": True,
                            "wf_thumb": make_waveform_thumb(u["rms"], 0.0, u["meta"]["duration"]),
                        })
                        tail_cursor = st_tail + seq_dur_f + int(round(1.0 * exact_fps))

            video_tracks_xml, audio_tracks_xml = [], []
            for fname in v_order:
                cfg = self.folder_configs[fname]
                r_def = ROLE_DEFS[cfg["role"]]
                lanes = lanes_by_folder.get(fname, [])
                for idx_l, lane in enumerate(lanes):
                    v_lane = [x for x in lane if x["meta"]["has_video"]]
                    if v_lane:
                        suffix = f" ({idx_l + 1})" if len(lanes) > 1 else ""
                        video_tracks_xml.append({
                            "folder": fname, "role": cfg["role"], "role_short": r_def["short"],
                            "stroke": r_def["stroke"], "fill": r_def["fill"],
                            "wave": r_def["wave"], "text": r_def["text"], "badge": r_def["badge"],
                            "track_name": f"[{cfg['role']}] {fname}{suffix}",
                            "track_enabled": True, "clip_enabled": True, "is_muted": False,
                            "color_res": r_def["v_color_res"] or "Blue",
                            "color_ppro": r_def["v_color_ppro"] or "Cerulean",
                            "clips": v_lane,
                        })

            for fname in a_order:
                cfg = self.folder_configs[fname]
                a_state = cfg["audio_state"]
                if a_state == "strip" or (a_state == "mute" and scratch_mode == "strip_scratch"):
                    continue
                is_muted = (a_state == "mute")
                r_def = ROLE_DEFS[cfg["role"]]
                a_col_res = "Lime" if (cfg["has_video"] and a_state == "clean") else (r_def["a_color_res"] or "Green")
                a_col_ppro = "Green" if (cfg["has_video"] and a_state == "clean") else (r_def["a_color_ppro"] or "Forest")
                prefix = "[SCRATCH - MUTED]" if is_muted else f"[{cfg['role']}]"
                lanes = lanes_by_folder.get(fname, [])
                for idx_l, lane in enumerate(lanes):
                    a_lane = [x for x in lane if x["meta"]["has_audio"]]
                    if a_lane:
                        suffix = f" ({idx_l + 1})" if len(lanes) > 1 else ""
                        audio_tracks_xml.append({
                            "folder": fname, "role": cfg["role"], "role_short": r_def["short"],
                            "stroke": r_def["stroke"], "fill": r_def["fill"],
                            "wave": r_def["wave"], "text": r_def["text"], "badge": r_def["badge"],
                            "track_name": f"{prefix} {fname}{suffix}",
                            "track_enabled": not is_muted,
                            "clip_enabled": not (is_muted and scratch_mode == "mute_and_disable"),
                            "is_muted": is_muted,
                            "color_res": a_col_res, "color_ppro": a_col_ppro,
                            "clips": a_lane,
                        })

            if (not single_track_mode) and unsynced_all:
                unsynced_zone_start_frame = max_synced_frame + int(round(4.0 * exact_fps))
                u_vid, u_clean, u_scratch = [], [], []
                for u in unsynced_all:
                    f_cfg = self.folder_configs[u["track"]]
                    seq_dur_f = max(1, int(round(u["meta"]["duration"] * exact_fps)))
                    pre_s = u.get("pre_start_sec", 0.0)
                    item = {
                        "seg_uid": next_seg_uid(), "meta": u["meta"],
                        "start_frame": tail_cursor, "end_frame": tail_cursor + seq_dur_f,
                        "in_sec": 0.0, "out_sec": u["meta"]["duration"],
                        "pre_start_sec": pre_s, "pre_end_sec": pre_s + u["meta"]["duration"],
                        "is_unsynced": True,
                        "wf_thumb": make_waveform_thumb(u["rms"], 0.0, u["meta"]["duration"]),
                    }
                    if u["meta"]["has_video"]:
                        u_vid.append(item)
                    if u["meta"]["has_audio"] and f_cfg["audio_state"] != "strip":
                        if f_cfg["audio_state"] == "clean":
                            u_clean.append(item)
                        elif scratch_mode != "strip_scratch":
                            u_scratch.append(item)
                    tail_cursor += seq_dur_f + int(round(1.0 * exact_fps))

                dr = ROLE_DEFS["DRONE"]
                if u_vid:
                    video_tracks_xml.append({
                        "folder": "Unsynced B-Roll", "role": "DRONE", "role_short": "B-ROLL",
                        "stroke": dr["stroke"], "fill": dr["fill"], "wave": dr["wave"], "text": dr["text"], "badge": dr["badge"],
                        "track_name": "[UNSYNCED B-ROLL]", "track_enabled": True, "clip_enabled": True,
                        "is_muted": False, "color_res": "Pink", "color_ppro": "Rose", "clips": u_vid,
                    })
                if u_clean:
                    audio_tracks_xml.append({
                        "folder": "Unsynced Audio", "role": "DRONE", "role_short": "UNSYNCED",
                        "stroke": dr["stroke"], "fill": dr["fill"], "wave": dr["wave"], "text": dr["text"], "badge": dr["badge"],
                        "track_name": "[UNSYNCED AUDIO]", "track_enabled": True, "clip_enabled": True,
                        "is_muted": False, "color_res": "Pink", "color_ppro": "Rose", "clips": u_clean,
                    })
                if u_scratch:
                    audio_tracks_xml.append({
                        "folder": "Unsynced Scratch", "role": "CAM_SUB", "role_short": "SCRATCH",
                        "stroke": "#94A3B8", "fill": "#F1F5F9", "wave": "#CBD5E1", "text": "#64748B", "badge": "#E2E8F0",
                        "track_name": "[UNSYNCED SCRATCH - MUTED]", "track_enabled": False,
                        "clip_enabled": (scratch_mode != "mute_and_disable"),
                        "is_muted": True, "color_res": "Tan", "color_ppro": "Tan", "clips": u_scratch,
                    })

            all_end_frames = [max_synced_frame] + [c["end_frame"] for tr in (video_tracks_xml + audio_tracks_xml) for c in tr["clips"]]
            total_frames = max(1, max(all_end_frames))

            exported = []
            if nle_mode in ("both", "resolve"):
                out_res = proj / f"Synced_{proj.name}_Resolve.xml"
                build_fcp7_xml(out_res, f"Synced_{proj.name}", fps_key, seq_w, seq_h, video_tracks_xml, audio_tracks_xml, total_frames, "resolve")
                exported.append(out_res.name)
                self.add_log(f"[XUẤT FILE] DaVinci Resolve XML: {out_res}")

            if nle_mode in ("both", "premiere"):
                out_ppro = proj / f"Synced_{proj.name}_Premiere.xml"
                build_fcp7_xml(out_ppro, f"Synced_{proj.name}", fps_key, seq_w, seq_h, video_tracks_xml, audio_tracks_xml, total_frames, "premiere")
                exported.append(out_ppro.name)
                self.add_log(f"[XUẤT FILE] Adobe Premiere Pro XML: {out_ppro}")

            (proj / "Sync_Analysis_Report.json").write_text(
                json.dumps(report_rows, ensure_ascii=False, indent=2), encoding="utf-8"
            )

            total_sec_ui = max(5.0, (total_frames / exact_fps) * 1.02)
            unsynced_sec_ui = (unsynced_zone_start_frame / exact_fps) if unsynced_zone_start_frame is not None else None

            def pack_ui_tracks(xml_list, letter):
                out = []
                for idx, tr in enumerate(xml_list, start=1):
                    code = f"{letter}{idx}"
                    clips_js = []
                    for c in tr["clips"]:
                        t_s = c["start_frame"] / exact_fps
                        t_e = c["end_frame"] / exact_fps
                        p_s = c.get("pre_start_sec", t_s)
                        p_e = p_s + max(0.05, t_e - t_s)
                        clips_js.append({
                            "uid": c.get("seg_uid"),
                            "name": c["meta"]["path"].name,
                            "folder": tr["folder"],
                            "track_code": code,
                            "pre_s": round(p_s, 3),
                            "pre_e": round(p_e, 3),
                            "target_s": round(t_s, 3),
                            "target_e": round(t_e, 3),
                            "z_score": round(float(c.get("z_score", 0.0)), 1),
                            "trimmed": bool(c.get("trimmed_overlap", False)),
                            "is_master": bool(c.get("is_master", False)),
                            "is_chrono_broll": bool(c.get("is_chrono_broll", False)),
                            "is_unsynced": bool(c.get("is_unsynced", False)),
                            "wf": c.get("wf_thumb", []),
                        })
                    out.append({
                        "code": code,
                        "folder": tr["folder"],
                        "role_short": tr["role_short"],
                        "stroke": tr["stroke"],
                        "fill": tr["fill"],
                        "wave": tr["wave"],
                        "text": tr["text"],
                        "badge": tr["badge"],
                        "is_muted": bool(tr["is_muted"]),
                        "clips": clips_js,
                    })
                return out

            ui_v = pack_ui_tracks(video_tracks_xml, "V")
            ui_a = pack_ui_tracks(audio_tracks_xml, "A")
            actual_total_sec = round(time.perf_counter() - t_job_start, 2)

            result_payload = {
                "exported_files": exported,
                "synced_count": synced_clip_count,
                "chrono_broll_count": chrono_broll_count,
                "total_count": total,
                "trimmed_count": total_trimmed,
                "unsynced_count": unsynced_tail_count,
                "actual_sec": actual_total_sec,
                "est_label_before": init_eta.get("est_label", "—"),
                "v_tracks": ui_v,
                "a_tracks": ui_a,
                "total_sec": round(total_sec_ui, 3),
                "unsynced_sec": round(unsynced_sec_ui, 3) if unsynced_sec_ui is not None else None,
                "fps_key": fps_key,
                "resolution": f"{seq_w}x{seq_h}",
            }

            self.add_log(f"=== HOÀN TẤT TRONG {actual_total_sec:.2f}s (Dự kiến ban đầu: {init_eta.get('est_label')}) ===")
            with self.lock:
                self.last_export_dir = str(proj)
                self.last_result = result_payload
                self.progress = 1.0
                self.eta_info["elapsed_sec"] = actual_total_sec
                self.eta_info["remaining_sec"] = 0.0
                self.eta_info["remaining_label"] = f"Xong: {actual_total_sec:.2f}s"
                self.status_text = (
                    f"Hoàn tất trong {actual_total_sec:.2f}s (Dự kiến {init_eta.get('est_label')}) — "
                    f"Khớp {synced_clip_count}/{total} clip • Đã xuất {', '.join(exported)}"
                )
        except Exception as exc:
            self.add_log(f"[LỖI]: {exc}")
            with self.lock:
                self.progress = 0.0
                self.status_text = f"Lỗi: {exc}"
        finally:
            with self.lock:
                self.is_running = False

BACKEND = AudioSyncBackend()

# ==============================================================================
# 6. GIAO DIỆN PASTEL BENTO v5.0 (TÍCH HỢP ƯỚC TÍNH ETA & ĐẾM NGƯỢC TRỰC TIẾP)
# ==============================================================================
# Giao dien Pastel Bento HTML5/CSS3/Canvas duoc nen Zlib+Base64 (khong dung dau nhay ba, chong loi cat dong 100%)
_PASTEL_HTML_B64 = (
    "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"
    "bk7jW17wsxv13LX/A7QSsTk="
)
PASTEL_BENTO_HTML = zlib.decompress(base64.b64decode(_PASTEL_HTML_B64)).decode("utf-8")

# ==============================================================================
# 7. LOCAL HTTP SERVER, CLI DIRECT MODE & CỬA SỔ WEBVIEW2
# ==============================================================================
class LocalStudioHandler(BaseHTTPRequestHandler):
    def log_message(self, format, *args):
        return

    def _send_json(self, payload: dict, status: int = 200):
        raw = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(raw)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(raw)

    def do_GET(self):
        parsed = urlparse(self.path)
        if parsed.path == "/":
            raw = PASTEL_BENTO_HTML.encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(raw)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(raw)
        elif parsed.path == "/api/init":
            st = BACKEND.serialize_project_state() if BACKEND.folder_configs else None
            self._send_json({"settings": BACKEND.settings, "state": st})
        elif parsed.path == "/api/status":
            with BACKEND.lock:
                payload = {
                    "is_running": BACKEND.is_running,
                    "progress": BACKEND.progress,
                    "status_text": BACKEND.status_text,
                    "eta": dict(BACKEND.eta_info),
                    "logs": list(BACKEND.log_lines[-150:]),
                    "result": BACKEND.last_result,
                }
            self._send_json(payload)
        else:
            self._send_json({"error": "Not found"}, 404)

    def do_POST(self):
        parsed = urlparse(self.path)
        length = int(self.headers.get("Content-Length") or 0)
        body = json.loads(self.rfile.read(length).decode("utf-8")) if length > 0 else {}

        if parsed.path == "/api/browse":
            chosen = BACKEND.browse_folder_dialog()
            if not chosen:
                self._send_json({"ok": False, "cancelled": True})
                return
            self._send_json(BACKEND.load_project_path(chosen))

        elif parsed.path == "/api/load_path":
            self._send_json(BACKEND.load_project_path(body.get("path", "")))

        elif parsed.path == "/api/settings":
            for k in ("nle", "fps", "track_layout", "search_accuracy", "broll_placement", "scratch_mode", "z_thresh"):
                if k in body:
                    BACKEND.settings[k] = body[k]
            BACKEND._save_prefs()
            state = BACKEND.serialize_project_state() if BACKEND.folder_configs else None
            self._send_json({"ok": True, "state": state})

        elif parsed.path == "/api/update_device":
            if "master_folder" in body:
                mf = body["master_folder"]
                if mf == AUTO_GRAPH_MASTER or mf in BACKEND.folder_configs:
                    BACKEND.master_folder = mf
                    BACKEND.apply_no_external_audio_guard()
            fname = body.get("folder")
            if fname in BACKEND.folder_configs:
                cfg = BACKEND.folder_configs[fname]
                if body.get("action") == "cycle_role":
                    cycle = ["CAM_MAIN", "CAM_SUB", "DRONE"] if cfg["has_video"] else ["MIXER", "LAV", "AMBIENT_REC"]
                    idx = cycle.index(cfg["role"]) if cfg["role"] in cycle else 0
                    new_role = cycle[(idx + 1) % len(cycle)]
                    cfg["role"] = new_role
                    cfg["audio_state"] = ROLE_DEFS[new_role]["default_audio"]
                elif body.get("action") == "set_audio" and body.get("audio_state") in ("clean", "mute", "strip"):
                    cfg["audio_state"] = body["audio_state"]
            self._send_json({"ok": True, "state": BACKEND.serialize_project_state()})

        elif parsed.path == "/api/start_sync":
            self._send_json(BACKEND.start_sync_job())

        elif parsed.path == "/api/open_export_dir":
            d = BACKEND.last_export_dir or BACKEND.project_dir
            if d and Path(d).is_dir():
                target = str(Path(d).resolve())
                if sys.platform == "win32":
                    os.startfile(target)
                elif sys.platform == "darwin":
                    subprocess.Popen(["open", target])
                else:
                    subprocess.Popen(["xdg-open", target])
            self._send_json({"ok": True})
        else:
            self._send_json({"error": "Not found"}, 404)

def start_local_server() -> int:
    sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    sock.bind(("127.0.0.1", 0))
    port = sock.getsockname()[1]
    sock.close()

    server = ThreadingHTTPServer(("127.0.0.1", port), LocalStudioHandler)
    t = threading.Thread(target=server.serve_forever, daemon=True)
    t.start()
    return port

def launch_edge_app_fallback(url: str):
    if sys.platform == "win32":
        candidates = [
            Path(os.environ.get("ProgramFiles(x86)", "C:\\Program Files (x86)")) / "Microsoft" / "Edge" / "Application" / "msedge.exe",
            Path(os.environ.get("ProgramFiles", "C:\\Program Files")) / "Microsoft" / "Edge" / "Application" / "msedge.exe",
            Path(os.environ.get("ProgramFiles", "C:\\Program Files")) / "Google" / "Chrome" / "Application" / "chrome.exe",
        ]
        for exe in candidates:
            if exe.is_file():
                proc = subprocess.Popen([str(exe), f"--app={url}", "--window-size=1260,860"])
                proc.wait()
                return
    webbrowser.open(url)
    threading.Event().wait()

def run_cli_headless(folder_arg: str):
    print(f"=== AudioSync Pro {APP_VERSION} (CLI Direct Mode) ===")
    loaded = BACKEND.load_project_path(folder_arg)
    if not loaded.get("ok"):
        print("LỖI:", loaded.get("error"))
        sys.exit(1)

    eta = loaded["state"]["eta"]
    print(f"⏱ Ước tính thời gian Sync: {eta['est_label']} ({eta['breakdown']})")
    res = BACKEND.start_sync_job(blocking=True)
    for ln in BACKEND.log_lines:
        print(ln)
    if not res.get("ok"):
        print("LỖI:", BACKEND.status_text)
        sys.exit(1)
    print("\n" + BACKEND.status_text)

def main():
    if len(sys.argv) > 1 and Path(sys.argv[1]).exists():
        run_cli_headless(sys.argv[1])
        return

    port = start_local_server()
    app_url = f"http://127.0.0.1:{port}/"
    win_title = f"AudioSync Pro {APP_VERSION} — DaVinci Resolve & Premiere Pro"

    if HAS_WEBVIEW:
        try:
            win = webview.create_window(
                win_title,
                url=app_url,
                width=1260,
                height=860,
                min_size=(1000, 720),
                background_color="#F4F6FB",
            )
            BACKEND.main_window = win
            webview.start()
            return
        except Exception:
            pass

    launch_edge_app_fallback(app_url)

if __name__ == "__main__":
    main()

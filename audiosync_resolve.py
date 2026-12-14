import os
import re
import sys
import time
import uuid
import json
import wave
import zlib
import base64
import shutil
import socket
import hashlib
import threading
import webbrowser
import unicodedata
import subprocess
from pathlib import Path
from collections import deque
from urllib.parse import urlparse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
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
# 1. CAU HINH HE THONG & LOI DSP v6.2 (24-BAND LOG-SPECTRAL + 8KHZ RAW GCC-PHAT)
# ==============================================================================
APP_VERSION = "v6.3 Ultra 24-Band + 8kHz GCC-PHAT"
PREFS_FILE = Path.home() / ".audiosync_pro_v62_prefs.json"

RAW_SR = 8000
STFT_NPERSEG = 256
STFT_HOP = 80
STFT_NOVERLAP = STFT_NPERSEG - STFT_HOP  # 176 -> 100 Hz (10ms/frame, 129 freq bins)
FP_SR = RAW_SR // STFT_HOP               # 100 Hz
PPRO_TICKS_PER_SEC = 254016000000

VIDEO_EXTS = {".mp4", ".mov", ".mxf", ".mkv", ".avi", ".mts", ".m2ts", ".webm"}
AUDIO_EXTS = {".wav", ".mp3", ".m4a", ".aac", ".flac", ".aif", ".aiff", ".ogg"}
MEDIA_EXTS = VIDEO_EXTS | AUDIO_EXTS

FP_CACHE_DIRNAME = ".audiosync_cache_v62"
IGNORE_DIRS = {
    FP_CACHE_DIRNAME, ".audiosync_cache_v6", ".audiosync_cache_v5",
    ".spectral_cache_v4", "_DriftFixed_Audio", ".git", "__pycache__", "build", "dist"
}

AUTO_GRAPH_MASTER = "__AUTO_GRAPH__"
PREVIEW_WAV_NAME = "Sync_Check_Preview_15s.wav"
WIN_NO_WINDOW = subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0


def _resolve_bundled_bin(name: str) -> str:
    exe = f"{name}.exe" if sys.platform == "win32" else name
    if hasattr(sys, "_MEIPASS"):
        p = Path(sys._MEIPASS) / exe
        if p.is_file():
            return str(p)
    bases = [Path(sys.executable).resolve().parent]
    if "__file__" in globals():
        bases.append(Path(__file__).resolve().parent)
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

ROLE_DEFS = {
    "MIXER": {
        "label": "Mixer / Master Audio", "short": "MIXER",
        "v_prio": None, "a_prio": 10,
        "v_color_res": None, "a_color_res": "Green",
        "v_color_ppro": None, "a_color_ppro": "Forest",
        "stroke": "#10B981", "fill": "#DCFCE7", "wave": "#34D399", "text": "#065F46", "badge": "#A7F3D0",
        "default_audio": "clean",
    },
    "LAV": {
        "label": "Mic cài áo / Wireless", "short": "MIC CÀI ÁO",
        "v_prio": None, "a_prio": 20,
        "v_color_res": None, "a_color_res": "Teal",
        "v_color_ppro": None, "a_color_ppro": "Caribbean",
        "stroke": "#14B8A6", "fill": "#CCFBF1", "wave": "#2DD4BF", "text": "#115E59", "badge": "#99F6E4",
        "default_audio": "clean",
    },
    "AMBIENT_REC": {
        "label": "Recorder / Boom", "short": "RECORDER",
        "v_prio": None, "a_prio": 30,
        "v_color_res": None, "a_color_res": "Purple",
        "v_color_ppro": None, "a_color_ppro": "Lavender",
        "stroke": "#A855F7", "fill": "#F3E8FF", "wave": "#C084FC", "text": "#6B21A8", "badge": "#E9D5FF",
        "default_audio": "clean",
    },
    "CAM_MAIN": {
        "label": "Máy chính (Cam A)", "short": "CAM CHÍNH",
        "v_prio": 10, "a_prio": 80,
        "v_color_res": "Blue", "a_color_res": "Tan",
        "v_color_ppro": "Cerulean", "a_color_ppro": "Tan",
        "stroke": "#3B82F6", "fill": "#DBEAFE", "wave": "#60A5FA", "text": "#1E40AF", "badge": "#BFDBFE",
        "default_audio": "mute",
    },
    "CAM_SUB": {
        "label": "Máy phụ (Cam B/C)", "short": "CAM PHỤ",
        "v_prio": 20, "a_prio": 85,
        "v_color_res": "Orange", "a_color_res": "Tan",
        "v_color_ppro": "Mango", "a_color_ppro": "Tan",
        "stroke": "#F97316", "fill": "#FFEDD5", "wave": "#FB923C", "text": "#9A3412", "badge": "#FED7AA",
        "default_audio": "mute",
    },
    "DRONE": {
        "label": "Flycam / B-Roll", "short": "FLYCAM",
        "v_prio": 30, "a_prio": 88,
        "v_color_res": "Yellow", "a_color_res": "Tan",
        "v_color_ppro": "Rose", "a_color_ppro": "Tan",
        "stroke": "#EC4899", "fill": "#FCE7F3", "wave": "#F472B6", "text": "#9D174D", "badge": "#FBCFE8",
        "default_audio": "strip",
    },
}


def _build_log_filterbank_24(n_fft_bins: int = 129, sr: int = 8000, n_bands: int = 24,
                             fmin: float = 140.0, fmax: float = 3850.0) -> np.ndarray:
    freqs = np.linspace(0.0, sr / 2.0, n_fft_bins)
    edges = np.geomspace(fmin, fmax, n_bands + 2)
    fb = np.zeros((n_bands, n_fft_bins), dtype=np.float32)
    for b in range(n_bands):
        fl, fc, fr = edges[b], edges[b + 1], edges[b + 2]
        tri = np.maximum(0.0, np.minimum((freqs - fl) / max(1e-6, fc - fl), (fr - freqs) / max(1e-6, fr - fc)))
        s = float(np.sum(tri))
        if s > 0:
            fb[b] = tri / s
    return fb


LOG_FB_24 = _build_log_filterbank_24()


# ==============================================================================
# 2. UOC TINH THOI GIAN SYNC & PHAN NHOM TRACK THONG MINH (CA CHIA FOLDER & PHANG)
# ==============================================================================
def format_eta_vn(seconds: float) -> str:
    seconds = max(0.0, float(seconds))
    if seconds < 1.0:
        return "< 1 giây"
    if seconds < 60.0:
        return f"~{seconds:.1f} giây"
    return f"~{int(seconds // 60)} phút {int(round(seconds % 60)):02d} giây"


def cache_key_for_file(path: Path, st_stat=None) -> str:
    st = st_stat or path.stat()
    sig = f"v62|{path.resolve()}|{st.st_size}|{st.st_mtime_ns}"
    return hashlib.sha1(sig.encode("utf-8")).hexdigest()[:20]


def estimate_project_sync_time(tracks_files: dict, cache_root: Path, speed_factor: float = 1.0) -> dict:
    workers = min(12, max(2, os.cpu_count() or 4))
    total_files, cached_files = 0, 0
    wav_mb, video_mb = 0.0, 0.0
    uncached_vid, uncached_aud = 0, 0

    for flist in tracks_files.values():
        for fp in flist:
            total_files += 1
            try:
                st = fp.stat()
                sz_mb = st.st_size / (1024.0 * 1024.0)
                if (cache_root / f"{cache_key_for_file(fp, st)}.npz").is_file():
                    cached_files += 1
                    continue
                if fp.suffix.lower() == ".wav":
                    wav_mb += sz_mb
                    uncached_aud += 1
                elif fp.suffix.lower() in AUDIO_EXTS:
                    video_mb += sz_mb * 1.4
                    uncached_aud += 1
                else:
                    video_mb += sz_mb
                    uncached_vid += 1
            except Exception:
                uncached_vid += 1

    eff_parallel = max(1.5, workers * 0.65)
    t_cache = cached_files * 0.004
    t_wav = (wav_mb / 320.0) + (uncached_aud * 0.02 / eff_parallel)
    t_vid = ((uncached_vid + uncached_aud) * 0.085 / eff_parallel) + (video_mb / (65.0 * eff_parallel))
    decode_sec = (t_cache + t_wav + t_vid) * max(0.35, min(3.0, speed_factor))

    n_tracks = max(1, len(tracks_files))
    est_pairs = total_files * min(7, max(1, n_tracks - 1))
    match_sec = 0.14 + est_pairs * 0.022
    xml_sec = 0.08 + total_files * 0.002
    total_est = max(0.25, decode_sec + match_sec + xml_sec)

    return {
        "estimated_sec": round(total_est, 2),
        "estimated_label": format_eta_vn(total_est),
        "decode_sec": round(decode_sec, 2),
        "match_sec": round(match_sec + xml_sec, 2),
        "cached_files": cached_files,
        "total_files": total_files,
        "uncached_mb": round(wav_mb + video_mb, 1),
        "cpu_threads": workers,
    }


def strip_vn_accents(text: str) -> str:
    text = text.replace("đ", "d").replace("Đ", "D")
    nfkd = unicodedata.normalize("NFKD", text)
    return "".join(ch for ch in nfkd if not unicodedata.combining(ch))


PROXY_DIR_NAMES = {
    "sub", "thmbnl", "proxy", "proxies", "optimized media",
    "render files", ".peakfiles", "cacheclip", ".gallery",
}
CARD_WRAPPER_NAMES = {
    "private", "m4root", "clip", "dcim", "avchd", "bdmv",
    "stream", "xdroot", "contents", "general",
}
GROUP_CONTAINER_NAMES = {
    "video", "videos", "audio", "audios", "sound", "sounds",
    "am_thanh", "amthanh", "footage", "media", "source", "sources",
    "raw", "cam", "cams", "camera", "cameras", "may_quay", "mayquay",
    "quay", "mic", "mics", "recorder", "recorders",
}


def natural_sort_key(path_or_str) -> tuple:
    s = path_or_str.name if isinstance(path_or_str, Path) else str(path_or_str)
    parts = re.split(r"(\d+)", s.lower())
    return tuple(int(p) if p.isdigit() else p for p in parts)


def _slug_name(name: str) -> str:
    return re.sub(r"[^a-z0-9]+", "_", strip_vn_accents(name).lower()).strip("_")


def _is_ignored_or_proxy_path(rel_parts: tuple) -> bool:
    for part in rel_parts[:-1]:
        low = part.lower()
        if part in IGNORE_DIRS or part.startswith(".") or low in PROXY_DIR_NAMES:
            return True
    return False


def _collect_clean_media_files(folder: Path) -> list:
    raw_files = []
    for f in folder.rglob("*"):
        if not f.is_file() or f.name.startswith(".") or f.name.startswith("Sync_Check_Preview"):
            continue
        if f.suffix.lower() not in MEDIA_EXTS:
            continue
        rel_parts = f.relative_to(folder).parts
        if _is_ignored_or_proxy_path(rel_parts):
            continue
        stem_low = f.stem.lower()
        if stem_low.endswith("_proxy") or stem_low.endswith("-proxy"):
            continue
        raw_files.append(f)
    if not raw_files:
        return []
    stems_upper = {f.stem.upper() for f in raw_files}
    filtered = []
    for f in raw_files:
        m_sony_sub = re.match(r"^(.+)S0[1-3]$", f.stem.upper())
        if m_sony_sub and m_sony_sub.group(1) in stems_upper:
            continue
        filtered.append(f)
    filtered.sort(key=natural_sort_key)
    return filtered


def auto_discover_tracks(root_dir: Path) -> dict:
    valid_subdirs = sorted(
        [
            d for d in root_dir.iterdir()
            if d.is_dir() and d.name not in IGNORE_DIRS
            and not d.name.startswith(".") and d.name.lower() not in PROXY_DIR_NAMES
        ],
        key=natural_sort_key,
    )
    tracks = {}
    for d in valid_subdirs:
        d_slug = _slug_name(d.name)
        child_dirs = sorted(
            [
                cd for cd in d.iterdir()
                if cd.is_dir() and cd.name not in IGNORE_DIRS
                and not cd.name.startswith(".") and cd.name.lower() not in PROXY_DIR_NAMES
            ],
            key=natural_sort_key,
        )
        if (
            d_slug in GROUP_CONTAINER_NAMES
            and child_dirs
            and not all(_slug_name(cd.name) in CARD_WRAPPER_NAMES for cd in child_dirs)
        ):
            for cd in child_dirs:
                files = _collect_clean_media_files(cd)
                if files:
                    t_label = cd.name if cd.name not in tracks else f"{d.name}_{cd.name}"
                    tracks[t_label] = files
            loose = sorted(
                [
                    f for f in d.iterdir()
                    if f.is_file() and not f.name.startswith(".")
                    and not f.name.startswith("Sync_Check_Preview")
                    and f.suffix.lower() in MEDIA_EXTS
                ],
                key=natural_sort_key,
            )
            for fp in loose:
                is_aud = fp.suffix.lower() in AUDIO_EXTS
                tracks[f"{d.name}_{fp.stem[:20]}"] = [fp]
        else:
            files = _collect_clean_media_files(d)
            if files:
                tracks[d.name] = files

    direct_files = sorted(
        [
            f for f in root_dir.iterdir()
            if f.is_file() and not f.name.startswith(".")
            and f.suffix.lower() in MEDIA_EXTS
            and not f.name.startswith("Sync_Check_Preview")
        ],
        key=natural_sort_key,
    )

    if tracks:
        for fp in direct_files:
            is_aud = fp.suffix.lower() in AUDIO_EXTS
            t_key = f"00_MasterAudio_{fp.stem[:20]}" if is_aud else f"00_Video_{fp.stem[:20]}"
            tracks[t_key] = [fp]
        return tracks

    for idx, fp in enumerate(direct_files, start=1):
        is_aud = fp.suffix.lower() in AUDIO_EXTS
        prefix = "Audio" if is_aud else "Cam"
        tracks[f"{idx:02d}_{prefix}_{fp.stem[:24]}"] = [fp]
    return tracks
def classify_device_folder(folder_name: str, has_video_files: bool) -> tuple:
    clean_ascii = strip_vn_accents(folder_name).lower()
    slug = re.sub(r"[^a-z0-9]+", "_", clean_ascii).strip("_")
    tokens = set(slug.split("_")) if slug else set()

    if not has_video_files:
        mixer_tokens = {"mixer", "mix", "soundboard", "board", "console", "line", "lineout", "pa", "foh", "banmix", "zoom", "master", "masteraudio", "music", "beat", "song", "nhac"}
        if (tokens & mixer_tokens) or "ban_mix" in slug or "master_audio" in slug:
            return "MIXER", "clean"
        lav_tokens = {"lav", "lavalier", "caiao", "dji", "rode", "hollyland", "lark", "saramonic", "wireless", "tx", "tx1", "tx2", "rx", "mc", "mic"}
        if (tokens & lav_tokens) or "cai_ao" in slug:
            return "LAV", "clean"
        return "AMBIENT_REC", "clean"

    if tokens & {"drone", "flycam", "mavic", "air3", "mini3", "mini4", "fpv", "inspire"}:
        return "DRONE", "strip"

    cam_audio_state = "clean" if ((tokens & {"clean", "xlr", "nomute", "giutieng"}) or "giu_tieng" in slug) else "mute"
    main_cam_tokens = {"cama", "cam1", "maya", "may1", "main", "primary", "wide", "chinh", "toan", "center"}
    sub_explicit = (
        bool(tokens & {"camb", "camc", "camd", "cam2", "cam3", "cam4", "mayb", "mayc", "may2", "may3", "phu", "gimbal", "ronin", "close", "can"})
        or any(p in slug for p in ("cam_b", "cam_c", "cam_2", "cam_3", "may_b", "may_2", "may_phu", "goc_can"))
    )
    if not sub_explicit and ((tokens & main_cam_tokens) or any(p in slug for p in ("cam_a", "cam_01", "cam_1", "may_a", "may_1", "may_chinh"))):
        return "CAM_MAIN", cam_audio_state
    return "CAM_SUB", cam_audio_state


def make_waveform_thumb(rms_100, in_sec: float = 0.0, out_sec: float = None, n_bins: int = 96) -> list:
    if rms_100 is None or len(rms_100) == 0:
        return []
    s_idx = max(0, int(round(in_sec * FP_SR)))
    e_idx = len(rms_100) if out_sec is None else min(len(rms_100), max(s_idx + 1, int(round(out_sec * FP_SR))))
    sub = rms_100[s_idx:e_idx]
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


# ==============================================================================
# 3. GIAI MA SINGLE-PASS LOCK PTS=0 & VAN TAY PHO 24 BANG TAN + SONG AM 8KHZ
# ==============================================================================
def _try_fast_native_wav_read(path: Path):
    if path.suffix.lower() != ".wav":
        return None, None
    try:
        st = path.stat()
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
                "path": path, "mtime": st.st_mtime, "size_bytes": st.st_size,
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
                i32 = u8[:, 0].astype(np.int32) | (u8[:, 1].astype(np.int32) << 8) | (u8[:, 2].astype(np.int32) << 16)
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
                if target_len < int(0.75 * RAW_SR):
                    return meta, None
                samples_8k = np.interp(
                    np.linspace(0.0, 1.0, target_len, endpoint=False),
                    np.linspace(0.0, 1.0, len(mono), endpoint=False),
                    mono
                ).astype(np.float32)
            return meta, samples_8k
    except Exception:
        return None, None


def _parse_ffmpeg_stderr_metadata(stderr_text: str, path: Path, st_stat) -> dict:
    is_audio_ext = path.suffix.lower() in AUDIO_EXTS
    info = {
        "path": path, "mtime": st_stat.st_mtime, "size_bytes": st_stat.st_size,
        "duration": 0.0, "has_video": False, "has_audio": False,
        "width": 1920, "height": 1080, "fps": 0.0, "channels": 2, "sample_rate": 48000,
    }
    if not stderr_text:
        return info

    inp_section = stderr_text.split("Output #0", 1)[0]
    m_dur = re.search(r"Duration:\s*(\d+):(\d+):(\d+(?:\.\d+)?)", inp_section)
    if m_dur:
        info["duration"] = int(m_dur.group(1)) * 3600.0 + int(m_dur.group(2)) * 60.0 + float(m_dur.group(3))

    for line in inp_section.splitlines():
        if "Stream #" not in line:
            continue
        if "Video:" in line and not is_audio_ext and not info["has_video"]:
            if "attached pic" in line.lower():
                continue
            info["has_video"] = True
            m_res = re.search(r"([1-9]\d{2,4})x([1-9]\d{2,4})", line)
            if m_res:
                info["width"] = int(m_res.group(1))
                info["height"] = int(m_res.group(2))
            m_fps = re.search(r"(\d+(?:\.\d+)?)\s*fps", line) or re.search(r"(\d+(?:\.\d+)?)\s*tbr", line)
            if m_fps:
                fps_v = float(m_fps.group(1))
                if abs(fps_v - 23.98) < 0.02:
                    fps_v = 24000.0 / 1001.0
                elif abs(fps_v - 29.97) < 0.02:
                    fps_v = 30000.0 / 1001.0
                elif abs(fps_v - 59.94) < 0.02:
                    fps_v = 60000.0 / 1001.0
                info["fps"] = fps_v
        elif "Audio:" in line and not info["has_audio"]:
            info["has_audio"] = True
            m_sr = re.search(r"(\d{4,6})\s*Hz", line)
            if m_sr:
                info["sample_rate"] = int(m_sr.group(1))
            low = line.lower()
            if "mono" in low or "1 channels" in low:
                info["channels"] = 1
            elif "stereo" in low or "2 channels" in low:
                info["channels"] = 2
            else:
                m_ch = re.search(r"(\d+)\s*channels", low)
                if m_ch:
                    info["channels"] = max(1, int(m_ch.group(1)))
    return info


def probe_media_fallback(path: Path, st_stat) -> dict:
    info = {
        "path": path, "mtime": st_stat.st_mtime, "size_bytes": st_stat.st_size,
        "duration": 0.0, "has_video": False, "has_audio": False,
        "width": 1920, "height": 1080, "fps": 0.0, "channels": 2, "sample_rate": 48000,
    }
    cmd = [
        FFPROBE_BIN, "-v", "error",
        "-show_entries", "format=duration:stream=codec_type,width,height,avg_frame_rate,r_frame_rate,channels,sample_rate,duration",
        "-of", "json", str(path)
    ]
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, encoding="utf-8", errors="replace", creationflags=WIN_NO_WINDOW)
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
            for rate_key in ("avg_frame_rate", "r_frame_rate"):
                r_fps = st.get(rate_key, "0/1")
                if "/" in r_fps:
                    n, d = r_fps.split("/", 1)
                    if float(d) > 0 and float(n) > 0:
                        val = float(n) / float(d)
                        if 10.0 <= val <= 240.0:
                            info["fps"] = val
                            break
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


def extract_pro_features_from_pcm(samples_8k: np.ndarray):
    if samples_8k is None or len(samples_8k) < int(0.75 * RAW_SR):
        return None, None, None
    pk = float(np.max(np.abs(samples_8k)))
    if pk < 1e-5:
        return None, None, None
    norm_s = (samples_8k / pk).astype(np.float32)

    _, _, zxx = stft(
        norm_s, fs=RAW_SR, nperseg=STFT_NPERSEG, noverlap=STFT_NOVERLAP,
        boundary="zeros", padded=True
    )
    mag = np.abs(zxx)
    if mag.shape[1] < int(0.75 * FP_SR):
        return None, None, None

    bands = LOG_FB_24 @ mag  # (24, T_100hz)
    p90 = np.percentile(bands, 90, axis=1, keepdims=True)
    scale = np.maximum(p90, np.max(bands, axis=1, keepdims=True) * 0.05) + 1e-7
    log_b = np.log1p((bands / scale) * 8.0)

    win_t = max(5, int(0.6 * FP_SR))
    mod_zm = log_b - uniform_filter1d(log_b, size=win_t, axis=1)
    # Khu mau EQ mic & nhip trong bang thong rong -> Giu ro giai dieu / formant loi thoai!
    spec_contrast = mod_zm - np.mean(mod_zm, axis=0, keepdims=True) * 0.65

    onset = np.pad(np.maximum(0.0, log_b[:, 1:] - log_b[:, :-1]), ((0, 0), (1, 0)), mode="edge")
    onset_zm = onset - uniform_filter1d(onset, size=win_t, axis=1)

    s_std = np.std(spec_contrast, axis=1, keepdims=True) + 1e-7
    o_std = np.std(onset_zm, axis=1, keepdims=True) + 1e-7

    fp_24 = (0.72 * (spec_contrast / s_std) + 0.68 * (onset_zm / o_std)).astype(np.float32)
    rms_100 = np.mean(log_b, axis=0).astype(np.float32)
    pcm_i16 = np.clip(norm_s * 32767.0, -32768, 32767).astype(np.int16)
    return fp_24, rms_100, pcm_i16


def decode_and_fingerprint_v62(path: Path, cache_root: Path):
    st_stat = path.stat()
    c_key = cache_key_for_file(path, st_stat)
    cache_file = cache_root / f"{c_key}.npz"

    if cache_file.is_file():
        try:
            with np.load(str(cache_file), allow_pickle=False) as npz:
                meta = json.loads(str(npz["meta_json"]))
                meta["path"] = path
                meta["size_bytes"] = st_stat.st_size
                has_fp = bool(npz["has_fp"])
                fp24 = npz["fp24"].astype(np.float32) if has_fp else None
                rms = npz["rms"].astype(np.float32) if has_fp else None
                pcm = npz["pcm"] if has_fp else None
                return meta, fp24, rms, pcm, True
        except Exception:
            pass

    wav_meta, wav_pcm = _try_fast_native_wav_read(path)
    if wav_meta is not None:
        fp24, rms, pcm = extract_pro_features_from_pcm(wav_pcm)
        meta = wav_meta
    else:
        # aresample=async=1:first_pts=0 ep mau am thanh dau tien khop 100% voi PTS=0.000s cua khung hinh Video dau tien!
        cmd = [
            FFMPEG_BIN, "-hide_banner", "-nostats", "-nostdin", "-threads", "1",
            "-i", str(path),
            "-vn", "-ac", "1", "-ar", str(RAW_SR),
            "-af", "aresample=async=1:first_pts=0,highpass=f=140,lowpass=f=3850",
            "-f", "f32le", "pipe:1"
        ]
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, creationflags=WIN_NO_WINDOW)
        stderr_txt = proc.stderr.decode("utf-8", errors="replace") if proc.stderr else ""
        meta = _parse_ffmpeg_stderr_metadata(stderr_txt, path, st_stat)

        if meta["duration"] <= 0.0 or (meta["has_video"] and meta["fps"] <= 0.0):
            meta = probe_media_fallback(path, st_stat)

        if proc.stdout and len(proc.stdout) >= int(0.75 * RAW_SR) * 4:
            meta["has_audio"] = True
            samples_8k = np.frombuffer(proc.stdout, dtype=np.float32)
            if meta["duration"] <= 0.0:
                meta["duration"] = len(samples_8k) / float(RAW_SR)
            fp24, rms, pcm = extract_pro_features_from_pcm(samples_8k)
        else:
            fp24, rms, pcm = None, None, None

    try:
        cache_root.mkdir(parents=True, exist_ok=True)
        meta_ser = {k: v for k, v in meta.items() if k != "path"}
        if fp24 is not None and rms is not None and pcm is not None:
            np.savez_compressed(
                str(cache_file),
                meta_json=json.dumps(meta_ser),
                has_fp=True,
                fp24=fp24.astype(np.float16),
                rms=rms.astype(np.float16),
                pcm=pcm,
            )
        else:
            np.savez_compressed(str(cache_file), meta_json=json.dumps(meta_ser), has_fp=False)
    except Exception:
        pass

    return meta, fp24, rms, pcm, False


# ==============================================================================
# 4. DONG CO KHOP LAI 2 TANG: 24-BAND RFFT (100HZ) -> RAW WAVEFORM GCC-PHAT (8KHZ)
# ==============================================================================
def verify_and_refine_gcc_phat_8k(ref_pcm_i16: np.ndarray, qry_pcm_i16: np.ndarray,
                                  ref_rms100: np.ndarray, qry_rms100: np.ndarray,
                                  cand_offset_sec: float, search_tol_sec: float = 0.25) -> tuple:
    if ref_pcm_i16 is None or qry_pcm_i16 is None:
        return cand_offset_sec, 0.0

    n_ref = len(ref_pcm_i16)
    n_qry = len(qry_pcm_i16)
    off_samples = int(round(cand_offset_sec * RAW_SR))

    ov_r_start = max(0, off_samples)
    ov_r_end = min(n_ref, off_samples + n_qry)
    ov_len = ov_r_end - ov_r_start
    if ov_len < int(0.75 * RAW_SR):
        return cand_offset_sec, 0.0

    # Kiem tra toi da 3 cua so da dang tren vung giao nhau (nang luong chung cao nhat + 25% + 75%)
    win_samples = min(ov_len, int(16.0 * RAW_SR))
    slice_starts = [ov_r_start]

    if ov_len > win_samples + RAW_SR * 2:
        cand_starts = []
        if ref_rms100 is not None and qry_rms100 is not None:
            r100_s = max(0, ov_r_start // STFT_HOP)
            r100_e = min(len(ref_rms100), ov_r_end // STFT_HOP)
            q100_s = max(0, (ov_r_start - off_samples) // STFT_HOP)
            n_100 = min(r100_e - r100_s, len(qry_rms100) - q100_s)
            w100 = max(8, win_samples // STFT_HOP)
            if n_100 > w100:
                joint_act = uniform_filter1d(
                    ref_rms100[r100_s:r100_s + n_100] * qry_rms100[q100_s:q100_s + n_100],
                    size=w100
                )
                best_c = r100_s + int(np.argmax(joint_act))
                s_best = max(ov_r_start, min(ov_r_end - win_samples, best_c * STFT_HOP - win_samples // 2))
                cand_starts.append(s_best)
        s_q1 = ov_r_start + (ov_len - win_samples) // 4
        s_q3 = ov_r_start + (3 * (ov_len - win_samples)) // 4
        for sc in (s_q1, s_q3):
            if all(abs(sc - ex) >= RAW_SR * 3 for ex in cand_starts):
                cand_starts.append(sc)
        if cand_starts:
            slice_starts = cand_starts[:3]

    tol_samples = int(round(search_tol_sec * RAW_SR))
    best_phat_z = 0.0
    best_refined_sec = cand_offset_sec

    for sl_r_s in slice_starts:
        sl_q_s = sl_r_s - off_samples
        if sl_q_s < 0 or sl_q_s + win_samples > n_qry:
            continue

        r_pad_s = max(0, sl_r_s - tol_samples)
        r_pad_e = min(n_ref, sl_r_s + win_samples + tol_samples)

        ref_seg = ref_pcm_i16[r_pad_s:r_pad_e].astype(np.float64)
        qry_seg = qry_pcm_i16[sl_q_s:sl_q_s + win_samples].astype(np.float64)
        if len(ref_seg) < int(0.75 * RAW_SR) or len(qry_seg) < int(0.75 * RAW_SR):
            continue

        ref_seg -= np.mean(ref_seg)
        qry_seg -= np.mean(qry_seg)
        if np.std(ref_seg) < 1e-3 or np.std(qry_seg) < 1e-3:
            continue

        n_fft = next_fast_len(len(ref_seg) + len(qry_seg) - 1)
        r_spec = rfft(ref_seg, n=n_fft)
        q_spec = rfft(qry_seg, n=n_fft)

        freqs = np.fft.rfftfreq(n_fft, d=1.0 / RAW_SR)
        band_mask = (freqs >= 150.0) & (freqs <= 3850.0)
        if not np.any(band_mask):
            continue

        cross = r_spec * np.conj(q_spec)
        mag = np.abs(cross)
        nf_floor = float(np.percentile(mag[band_mask], 35)) + 1e-12
        phat = np.where(band_mask, cross / (np.power(mag, 0.78) + 0.12 * nf_floor), 0.0)
        cc = irfft(phat, n=n_fft)

        # Sua triet de loi Offset am: Dung chi so vong (lags % n_fft) de bat chinh xac ca lag am khi r_pad_s == 0!
        exp_lag = sl_r_s - r_pad_s
        lags = np.arange(exp_lag - tol_samples, exp_lag + tol_samples + 1)
        search_cc = cc[lags % n_fft]

        pk_i = int(np.argmax(search_cc))
        pk_v = float(search_cc[pk_i])

        bg_mask = np.ones(len(search_cc), dtype=bool)
        bg_mask[max(0, pk_i - 20):min(len(search_cc), pk_i + 21)] = False
        bg_vals = search_cc[bg_mask] if int(np.sum(bg_mask)) > 24 else search_cc
        bg_med = float(np.median(bg_vals))
        bg_mad = float(np.median(np.abs(bg_vals - bg_med))) * 1.4826 + 1e-12
        phat_z = (pk_v - bg_med) / bg_mad

        exact_lag = float(lags[pk_i])
        if 0 < pk_i < len(search_cc) - 1:
            y0, y1, y2 = float(search_cc[pk_i - 1]), pk_v, float(search_cc[pk_i + 1])
            d = y0 - 2.0 * y1 + y2
            if abs(d) > 1e-12:
                exact_lag += float(np.clip(0.5 * (y0 - y2) / d, -1.0, 1.0))

        ref_sec = ((r_pad_s + exact_lag) - sl_q_s) / float(RAW_SR)
        if phat_z > best_phat_z:
            best_phat_z = phat_z
            best_refined_sec = ref_sec

    return best_refined_sec, best_phat_z


class ProHybridAudioMatcher:
    def __init__(self, ref_fp24: np.ndarray, ref_rms100: np.ndarray, ref_pcm_i16: np.ndarray, max_qry_len: int):
        self.ref_fp = ref_fp24
        self.ref_rms = ref_rms100
        self.ref_pcm = ref_pcm_i16
        self.n_len = ref_fp24.shape[1]
        self.fft_len = next_fast_len(self.n_len + max(1, max_qry_len) - 1)
        self.ref_rfft = rfft(ref_fp24.astype(np.float32), n=self.fft_len, axis=1)
        self.ref_csum = np.concatenate(([0.0], np.cumsum(np.sum(ref_fp24.astype(np.float64) ** 2, axis=0))))
        self.mean_pwr = self.ref_csum[-1] / max(1, self.n_len)

    def match(self, qry_fp24: np.ndarray, qry_rms100: np.ndarray, qry_pcm_i16: np.ndarray,
              z_threshold: float = 6.0, top_k: int = 10) -> dict:
        l_len = qry_fp24.shape[1]
        n_len = self.n_len
        if n_len < int(0.75 * FP_SR) or l_len < int(0.75 * FP_SR):
            return {"synced": False, "offset_sec": 0.0, "z_score": 0.0, "phat_z": 0.0}

        full_len = n_len + l_len - 1
        if full_len <= self.fft_len:
            q_rfft = rfft(qry_fp24[:, ::-1].astype(np.float32), n=self.fft_len, axis=1)
            corr = irfft(np.sum(self.ref_rfft * q_rfft, axis=0), n=self.fft_len)[:full_len]
        else:
            fl = next_fast_len(full_len)
            corr = irfft(
                np.sum(rfft(self.ref_fp.astype(np.float32), n=fl, axis=1) * rfft(qry_fp24[:, ::-1].astype(np.float32), n=fl, axis=1), axis=0),
                n=fl
            )[:full_len]

        offsets = np.arange(full_len) - (l_len - 1)
        m_s = np.maximum(0, offsets)
        m_e = np.minimum(n_len, offsets + l_len)
        c_s = np.maximum(0, -offsets)
        c_e = np.minimum(l_len, n_len - offsets)
        ov_len = m_e - m_s

        shorter = min(n_len, l_len)
        min_ov = max(int(0.75 * FP_SR), min(int(3.0 * FP_SR), shorter // 2))
        c_csum = np.concatenate(([0.0], np.cumsum(np.sum(qry_fp24.astype(np.float64) ** 2, axis=0))))
        m_en = self.ref_csum[m_e] - self.ref_csum[m_s]
        c_en = c_csum[c_e] - c_csum[c_s]
        mean_c_pwr = c_csum[-1] / max(1, l_len)

        valid = (
            (ov_len >= min_ov)
            & (m_en >= 0.025 * self.mean_pwr * ov_len)
            & (c_en >= 0.025 * mean_c_pwr * ov_len)
        )
        if not np.any(valid):
            return {"synced": False, "offset_sec": 0.0, "z_score": 0.0, "phat_z": 0.0}

        raw_ncc = np.clip(corr / np.sqrt(np.maximum(1e-12, m_en * c_en)), -1.0, 1.0)
        ref_ov = float(min(shorter, int(12.0 * FP_SR)))
        w_ncc = np.where(valid, raw_ncc * np.sqrt(np.minimum(1.0, ov_len / max(1.0, ref_ov))), -2.0)

        v_scores = w_ncc[valid]
        v_med = float(np.median(v_scores))
        v_mad = float(np.median(np.abs(v_scores - v_med))) * 1.4826 + 1e-9

        work = w_ncc.copy()
        guard = max(4, int(0.35 * FP_SR))
        cands = []
        for _ in range(top_k):
            bi = int(np.argmax(work))
            bv = float(work[bi])
            if bv <= -1.5:
                break
            cz = (bv - v_med) / v_mad
            rn = float(raw_ncc[bi])
            cands.append((float(offsets[bi]) / FP_SR, cz, rn))
            work[max(0, bi - guard):min(len(work), bi + guard + 1)] = -2.0

        if not cands:
            return {"synced": False, "offset_sec": 0.0, "z_score": 0.0, "phat_z": 0.0}

        best = None
        for c_off, c_z, r_ncc in cands:
            fine_off, phat_z = verify_and_refine_gcc_phat_8k(
                self.ref_pcm, qry_pcm_i16, self.ref_rms, qry_rms100, c_off
            )
            # Diem hop luc giua Pho 24 bang tan & Do nhon pha song am GCC-PHAT 8kHz:
            # Bat buoc phai co xac nhan pha song am that hoac tuong quan pho 24 bang cuc cao -> Tuyet doi khong ghep nham!
            synergy_z = max(0.0, c_z) * (1.0 + 0.48 * np.sqrt(max(0.0, phat_z)))
            is_valid = (
                (phat_z >= 6.2 and c_z >= 3.4 and r_ncc >= 0.06)
                or (phat_z >= 8.5 and r_ncc >= 0.04)
                or (synergy_z >= z_threshold * 2.0 and phat_z >= 5.0 and r_ncc >= 0.12)
                or (c_z >= max(z_threshold + 3.5, 10.5) and r_ncc >= 0.24)
            )
            if is_valid:
                # Uu tien ung vien co PHAT-Z va Synergy Z cao nhat (pha nhip nhac lap / hoi truong vang)
                rank_score = synergy_z + 1.8 * phat_z
                if best is None or rank_score > best["_rank"]:
                    best = {
                        "synced": True,
                        "offset_sec": fine_off,
                        "z_score": round(float(synergy_z), 2),
                        "phat_z": round(float(phat_z), 2),
                        "ncc": round(float(r_ncc), 3),
                        "_rank": rank_score,
                    }

        if best is not None:
            best.pop("_rank", None)
            return best
        return {"synced": False, "offset_sec": 0.0, "z_score": round(float(cands[0][1]), 2), "phat_z": 0.0}


def solve_all_pairs_graph_sync_v62(clips: list, z_threshold: float, progress_cb=None) -> int:
    audio_indices = [i for i, c in enumerate(clips) if c["fp24"] is not None]
    for c in clips:
        c["rec_start_ts"] = c["meta"]["mtime"] - c["meta"]["duration"]
    if not audio_indices:
        for c in clips:
            c["synced"] = False
        return 0

    # Xep thuan theo do dai am thanh giam dan: File Master / Clip quay dai nhat LUON lam truc neo chinh!
    sorted_by_dur = sorted(
        audio_indices,
        key=lambda i: (-clips[i]["fp24"].shape[1], 0 if not clips[i]["meta"]["has_video"] else 1)
    )

    parent_dsu = {i: i for i in audio_indices}

    def find_root(x):
        while parent_dsu[x] != x:
            parent_dsu[x] = parent_dsu[parent_dsu[x]]
            x = parent_dsu[x]
        return x

    def unite(a, b):
        ra, rb = find_root(a), find_root(b)
        if ra != rb:
            parent_dsu[rb] = ra

    edges = []
    pair_evals = 0
    total_anchors = len(sorted_by_dur)

    for pos_u, u in enumerate(sorted_by_dur):
        if len({find_root(i) for i in audio_indices}) <= 1:
            break

        candidates_v = [
            v for v in sorted_by_dur[pos_u + 1:]
            if clips[v]["track"] != clips[u]["track"] and find_root(v) != find_root(u)
        ]
        if not candidates_v:
            continue

        if progress_cb:
            progress_cb((pos_u + 1) / float(max(1, total_anchors)), clips[u]["path"].name)

        max_q = max(clips[v]["fp24"].shape[1] for v in candidates_v)
        matcher = ProHybridAudioMatcher(clips[u]["fp24"], clips[u]["rms"], clips[u]["pcm"], max_q)

        for v in candidates_v:
            if find_root(v) == find_root(u):
                continue
            pair_evals += 1
            res = matcher.match(clips[v]["fp24"], clips[v]["rms"], clips[v]["pcm"], z_threshold=z_threshold)
            if res["synced"]:
                edges.append((res["z_score"] + 1.5 * res["phat_z"], res["z_score"], res["phat_z"], u, v, res["offset_sec"]))
                # Chi hop nhat som (DSU prune) khi lien ket da cuc ky chac chan (PHAT-Z >= 9.0)
                if res["phat_z"] >= 9.0 and res["z_score"] >= 14.0:
                    unite(u, v)

    edges.sort(key=lambda e: -e[0])
    dsu_mst = {i: i for i in audio_indices}

    def mst_find(x):
        while dsu_mst[x] != x:
            dsu_mst[x] = dsu_mst[dsu_mst[x]]
            x = dsu_mst[x]
        return x

    adj = {i: [] for i in audio_indices}
    for _w, z_sc, phat_z, u, v, off_uv in edges:
        ru, rv = mst_find(u), mst_find(v)
        if ru != rv:
            dsu_mst[rv] = ru
            adj[u].append((v, +off_uv, z_sc, phat_z))
            adj[v].append((u, -off_uv, z_sc, phat_z))

    visited = set()
    components = []
    for start_node in sorted_by_dur:
        if start_node in visited:
            continue
        comp = []
        q = deque([start_node])
        visited.add(start_node)
        clips[start_node]["rel_offset"] = 0.0
        clips[start_node]["z_score"] = 99.9
        clips[start_node]["phat_z"] = 99.9
        clips[start_node]["is_master"] = True

        while q:
            curr = q.popleft()
            comp.append(curr)
            for nxt, d_off, edge_z, edge_pz in adj[curr]:
                if nxt not in visited:
                    visited.add(nxt)
                    clips[nxt]["rel_offset"] = clips[curr]["rel_offset"] + d_off
                    clips[nxt]["z_score"] = edge_z
                    clips[nxt]["phat_z"] = edge_pz
                    clips[nxt]["is_master"] = False
                    q.append(nxt)
        components.append(comp)

    # CHONG LON XON 100%: Chi nhung cum co >= 2 clip khop song am that voi nhau moi duoc dua vao vung Synced!
    # Cac file don le khong trung am thanh voi bat ky ai -> Danh dau Unsynced de day gon ve cuoi Timeline!
    all_tracks_count = len({clips[i]["track"] for i in audio_indices})
    synced_comps = [comp for comp in components if len(comp) >= 2 or all_tracks_count == 1]
    synced_comps.sort(key=lambda comp: min(clips[i]["rec_start_ts"] for i in comp))

    scene_cursor = 0.0
    synced_set = set()
    for scene_idx, comp in enumerate(synced_comps, start=1):
        min_rel = min(clips[i]["rel_offset"] for i in comp)
        max_end = 0.0
        for i in comp:
            c = clips[i]
            c["synced"] = True
            c["sync_method"] = "audio"
            c["scene"] = scene_idx
            c["timeline_sec"] = scene_cursor + (c["rel_offset"] - min_rel)
            max_end = max(max_end, c["timeline_sec"] + c["meta"]["duration"])
            synced_set.add(i)
        scene_cursor = max_end + 3.0

    for idx, c in enumerate(clips):
        if idx not in synced_set:
            c["synced"] = False
            c["sync_method"] = "unsynced"
            c["timeline_sec"] = 0.0

    return pair_evals


def place_unsynced_chronologically(clips: list) -> int:
    synced_clips = [c for c in clips if c.get("synced")]
    if len(synced_clips) < 2:
        return 0
    bias_by_track, all_biases = {}, []
    for c in synced_clips:
        b = c["timeline_sec"] - c["rec_start_ts"]
        bias_by_track.setdefault(c["track"], []).append(b)
        all_biases.append(b)
    global_med = float(np.median(all_biases))
    track_med = {t: float(np.median(vals)) for t, vals in bias_by_track.items()}
    max_tl = max(c["timeline_sec"] + c["meta"]["duration"] for c in synced_clips)
    placed = 0
    for c in clips:
        if c.get("synced"):
            continue
        # Chi dat theo gio quay neu CUNG MAY QUAY DO da co clip khop song am de hieu chuan dong ho!
        if c["track"] not in track_med:
            continue
        est_tl = c["rec_start_ts"] + track_med[c["track"]]
        if -10.0 <= est_tl <= max_tl + 120.0:
            c["synced"] = True
            c["sync_method"] = "chrono_time"
            c["timeline_sec"] = max(0.0, est_tl)
            c["z_score"] = 0.0
            c["phat_z"] = 0.0
            c["is_master"] = False
            placed += 1
    return placed


def compact_timeline_empty_gaps(all_track_lanes: list, max_gap_frames: int) -> int:
    intervals = sorted([
        (c["start_frame"], c["end_frame"])
        for lane in all_track_lanes for c in lane if not c.get("is_unsynced")
    ])
    if not intervals:
        return 0
    merged_spans = [list(intervals[0])]
    for s, e in intervals[1:]:
        if s <= merged_spans[-1][1]:
            merged_spans[-1][1] = max(merged_spans[-1][1], e)
        else:
            merged_spans.append([s, e])
    shifts, cum_shift, gaps_closed = [], 0, 0
    if merged_spans[0][0] > max_gap_frames:
        cum_shift += merged_spans[0][0]
        gaps_closed += 1
    shifts.append((merged_spans[0][0], cum_shift))
    for idx in range(1, len(merged_spans)):
        gap = merged_spans[idx][0] - merged_spans[idx - 1][1]
        if gap > max_gap_frames:
            cum_shift += (gap - max_gap_frames)
            gaps_closed += 1
        shifts.append((merged_spans[idx][0], cum_shift))
    if cum_shift == 0:
        return 0
    for lane in all_track_lanes:
        for c in lane:
            st, dur, active_shift = c["start_frame"], c["end_frame"] - c["start_frame"], 0
            for orig_s, sh in shifts:
                if st >= orig_s:
                    active_shift = sh
                else:
                    break
            c["start_frame"] = max(0, st - active_shift)
            c["end_frame"] = c["start_frame"] + dur
    return gaps_closed


# ==============================================================================
# 5. NGHE THU STEREO 15S KIEM CHUNG PHA, GOP 1 MAY = 1 TRACK & XUAT FCP7 XML
# ==============================================================================
def export_stereo_sync_check_wav(out_wav: Path, clips_list: list) -> bool:
    audio_synced = [c for c in clips_list if c.get("synced") and c.get("sync_method") == "audio" and c.get("pcm") is not None]
    if len(audio_synced) < 2:
        return False
    anchors = [c for c in audio_synced if c.get("is_master")]
    followers = [c for c in audio_synced if not c.get("is_master")]
    if not anchors or not followers:
        anchors = [audio_synced[0]]
        followers = audio_synced[1:]

    max_sec = max(c["timeline_sec"] + len(c["pcm"]) / float(RAW_SR) for c in audio_synced)
    n_tot = min(int(max_sec * RAW_SR) + RAW_SR, int(1800 * RAW_SR))
    if n_tot < RAW_SR:
        return False

    left = np.zeros(n_tot, dtype=np.float32)
    right = np.zeros(n_tot, dtype=np.float32)
    for c in anchors:
        s = max(0, int(round(c["timeline_sec"] * RAW_SR)))
        arr = c["pcm"].astype(np.float32) / 32768.0
        e = min(n_tot, s + len(arr))
        if e > s:
            left[s:e] += arr[:e - s]
    for c in followers:
        s = max(0, int(round(c["timeline_sec"] * RAW_SR)))
        arr = c["pcm"].astype(np.float32) / 32768.0
        e = min(n_tot, s + len(arr))
        if e > s:
            right[s:e] += arr[:e - s]

    win = min(n_tot, 15 * RAW_SR)
    joint = uniform_filter1d(np.abs(left) * np.abs(right), size=max(100, RAW_SR))
    if float(np.max(joint)) <= 1e-8:
        return False
    best_mid = int(np.argmax(joint))
    ws = max(0, min(n_tot - win, best_mid - win // 2))
    we = ws + win

    l_seg = left[ws:we] / (float(np.max(np.abs(left[ws:we]))) + 1e-6) * 0.85
    r_seg = right[ws:we] / (float(np.max(np.abs(right[ws:we]))) + 1e-6) * 0.85
    pcm16 = np.clip(np.column_stack([l_seg, r_seg]) * 32767.0, -32768, 32767).astype("<i2")
    with wave.open(str(out_wav), "wb") as wf:
        wf.setnchannels(2)
        wf.setsampwidth(2)
        wf.setframerate(RAW_SR)
        wf.writeframes(pcm16.tobytes())
    return out_wav.is_file()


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
    lanes = []
    for clip in sorted(clips, key=lambda c: (c["start_frame"], c["end_frame"])):
        for lane in lanes:
            if clip["start_frame"] >= lane[-1]["end_frame"]:
                lane.append(clip)
                break
        else:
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
        if not merged or c["start_frame"] >= merged[-1]["end_frame"]:
            merged.append(c)
            continue
        prev = merged[-1]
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
            clip_seg_f = min(max(1, int(round((tl_seq_frames / seq_exact_fps) * c_exact))), max(1, file_native_frames - clip_in_f))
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
# 6. BACKEND QUAN LY DU AN, ETA THOI GIAN THUC & CHE DO CHONG SYNC LON XON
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
            "broll_mode": "tail",           # Mac dinh "tail" de KHONG bao gio chen B-Roll lon xon vao giua Timeline!
            "remove_gaps": False,
            "scratch_mode": "mute_and_disable",
            "z_thresh": 6.0,
            "hw_speed_factor": 1.0,
        }
        self.pre_estimate = None
        self.is_running = False
        self.progress = 0.0
        self.elapsed_sec = 0.0
        self.eta_sec = 0.0
        self.speed_mb_s = 0.0
        self.status_text = "Sẵn sàng — Chọn thư mục quay để xem ngay Thời gian Sync ước tính"
        self.log_lines = []
        self.last_result = None
        self.last_export_dir = ""
        self.preview_wav_path = ""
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

    def update_live_eta(self, pct: float, start_t: float, done_mb: float, total_mb: float, text: str):
        elapsed = max(0.01, time.perf_counter() - start_t)
        pct_clamped = max(0.01, min(0.99, float(pct)))
        mb_s = (done_mb / elapsed) if done_mb > 0 else 0.0

        init_est = self.pre_estimate["estimated_sec"] if self.pre_estimate else 5.0
        empirical_total = elapsed / pct_clamped
        weight_emp = min(1.0, pct_clamped * 1.6)
        blended_total = weight_emp * empirical_total + (1.0 - weight_emp) * init_est
        rem = max(0.0, blended_total - elapsed)

        with self.lock:
            self.progress = max(0.0, min(1.0, float(pct)))
            self.elapsed_sec = round(elapsed, 1)
            self.eta_sec = round(rem, 1)
            self.speed_mb_s = round(mb_s, 1)
            self.status_text = text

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

    def refresh_time_estimate(self):
        if not self.project_dir or not self.tracks_files:
            self.pre_estimate = None
            return None
        cache_root = Path(self.project_dir) / FP_CACHE_DIRNAME
        active_tracks = {k: v for k, v in self.tracks_files.items() if k in self.folder_configs and v}
        self.pre_estimate = estimate_project_sync_time(
            active_tracks, cache_root, speed_factor=float(self.settings.get("hw_speed_factor", 1.0))
        )
        return self.pre_estimate

    def serialize_project_state(self) -> dict:
        v_order, a_order = self.compute_sorted_orders()
        v_idx = {n: i + 1 for i, n in enumerate(v_order)}
        a_idx = {n: i + 1 for i, n in enumerate(a_order)}
        scratch_mode = self.settings.get("scratch_mode", "mute_and_disable")
        est = self.refresh_time_estimate()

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
            "estimate": est,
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
                "$f.Description = 'Chon thu muc buoi quay can Sync am thanh'; "
                "$f.ShowNewFolderButton = $false; "
                "if ($f.ShowDialog() -eq 'OK') { [Console]::Out.Write($f.SelectedPath) }"
            )
            proc = subprocess.run(["powershell", "-NoProfile", "-STA", "-Command", ps_script], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, encoding="utf-8", errors="replace", creationflags=WIN_NO_WINDOW)
            return proc.stdout.strip()
        return ""

    def load_project_path(self, folder_str: str) -> dict:
        p = Path(folder_str.strip().strip('"'))
        if p.is_file():
            p = p.parent
        if not p.is_dir():
            return {"ok": False, "error": f"Không tìm thấy thư mục: {folder_str}"}

        subdirs_here = [d for d in p.iterdir() if d.is_dir() and d.name not in IGNORE_DIRS and not d.name.startswith(".")]
        has_sub_media = any(any(f.is_file() and f.suffix.lower() in MEDIA_EXTS for f in sd.rglob("*")) for sd in subdirs_here)
        has_direct_media = any(f.is_file() and f.suffix.lower() in MEDIA_EXTS and not f.name.startswith("Sync_Check_Preview") for f in p.iterdir())
        if not has_sub_media and p.parent.is_dir():
            # Neu nguoi dung lỡ bam chon nham vao 1 folder con (VD: Cam_A) thay vi folder cha cua buoi quay -> Tu nhay len folder cha!
            parent_siblings = [
                d for d in p.parent.iterdir()
                if d.is_dir() and d.name not in IGNORE_DIRS and not d.name.startswith(".")
                and any(f.is_file() and f.suffix.lower() in MEDIA_EXTS for f in d.iterdir())
            ]
            if len(parent_siblings) >= 2 and p in parent_siblings and has_direct_media:
                # Chi nhay len cha neu thu muc hien tai khong phai la mot thu muc phang doc lap chua nhieu loai thiet bi
                exts_here = {f.suffix.lower() for f in p.iterdir() if f.is_file() and f.suffix.lower() in MEDIA_EXTS}
                if not (exts_here & VIDEO_EXTS and exts_here & AUDIO_EXTS):
                    p = p.parent

        discovered = auto_discover_tracks(p)
        if not discovered:
            return {"ok": False, "error": "Không tìm thấy file Video (.MP4, .MOV, .MXF...) hay Audio (.WAV, .MP3...) nào trong thư mục này."}

        self.project_dir = str(p)
        self.tracks_files = discovered
        self.folder_configs.clear()
        for t_name, files in discovered.items():
            has_vid = any(f.suffix.lower() in VIDEO_EXTS for f in files)
            role, a_state = classify_device_folder(t_name, has_vid)
            self.folder_configs[t_name] = {
                "role": role, "audio_state": a_state,
                "has_video": has_vid, "count": len(files),
            }

        self.master_folder = AUTO_GRAPH_MASTER
        self.apply_no_external_audio_guard()
        self.last_result = None
        self.preview_wav_path = ""
        st = self.serialize_project_state()
        est = st["estimate"]
        est_txt = est["estimated_label"] if est else "~vài giây"
        with self.lock:
            self.progress = 0.0
            self.status_text = f"Đã nạp '{p.name}' ({st['total_clips']} file) • Ước tính thời gian Sync: {est_txt}"
        self.add_log(f"Đã nạp dự án: {p} ({len(self.folder_configs)} nhánh, {st['total_clips']} file) | Ước tính: {est_txt}")
        return {"ok": True, "state": st}

    def start_sync_job(self, blocking: bool = False) -> dict:
        if self.is_running:
            return {"ok": False, "error": "Đang xử lý đồng bộ, vui lòng đợi..."}
        if not self.project_dir or not Path(self.project_dir).is_dir() or not self.folder_configs:
            return {"ok": False, "need_folder": True, "error": "Chưa chọn thư mục buổi quay."}

        self.refresh_time_estimate()
        self._save_prefs()
        with self.lock:
            self.is_running = True
            self.progress = 0.02
            self.elapsed_sec = 0.0
            self.eta_sec = self.pre_estimate["estimated_sec"] if self.pre_estimate else 3.0
            self.speed_mb_s = 0.0
            self.status_text = "Đang khởi động giải mã PTS=0 & trích phổ 24 băng tần + PCM 8kHz..."
            self.log_lines.clear()
            self.last_result = None

        if blocking:
            self._worker_sync()
            return {"ok": self.last_result is not None, "result": self.last_result}

        threading.Thread(target=self._worker_sync, daemon=True).start()
        return {"ok": True}

    def _worker_sync(self):
        t_job_start = time.perf_counter()
        try:
            proj = Path(self.project_dir)
            master_choice = self.master_folder
            nle_mode = self.settings.get("nle", "both")
            single_track_mode = (self.settings.get("track_layout", "single_track") == "single_track")
            broll_mode = self.settings.get("broll_mode", "tail")
            remove_gaps = bool(self.settings.get("remove_gaps", False))
            scratch_mode = self.settings.get("scratch_mode", "mute_and_disable")
            z_th = float(self.settings.get("z_thresh", 6.0))
            fps_choice = self.settings.get("fps", "Auto")

            tracks_files = {k: v for k, v in self.tracks_files.items() if k in self.folder_configs and v}
            all_entries = [(t_name, fp) for t_name, flist in tracks_files.items() for fp in flist]
            total = len(all_entries)
            if total == 0:
                raise RuntimeError("Không có file media hợp lệ để phân tích.")

            total_bytes = sum(fp.stat().st_size for _, fp in all_entries)
            total_mb = total_bytes / (1024.0 * 1024.0)
            cache_root = proj / FP_CACHE_DIRNAME
            est_init = self.pre_estimate["estimated_sec"] if self.pre_estimate else 3.0
            self.add_log(
                f"=== BẮT ĐẦU SYNC v6.2: {proj.name} ({total} file, {total_mb:.1f} MB) | Dự kiến: {format_eta_vn(est_init)} ==="
            )

            clips_list = [None] * total
            done = 0
            done_mb = 0.0
            cache_hits = 0

            def process_one(idx_item):
                idx, (t_name, fp) = idx_item
                m, fp24, rms_e, pcm_i16, hit = decode_and_fingerprint_v62(fp, cache_root)
                return idx, t_name, fp, m, fp24, rms_e, pcm_i16, hit

            workers = min(12, max(2, os.cpu_count() or 4))
            t_decode_start = time.perf_counter()
            with ThreadPoolExecutor(max_workers=workers) as ex:
                futures = [ex.submit(process_one, (i, item)) for i, item in enumerate(all_entries)]
                for fut in as_completed(futures):
                    idx, t_name, fp, m, fp24, rms_e, pcm_i16, hit = fut.result()
                    if hit:
                        cache_hits += 1
                    done += 1
                    done_mb += m.get("size_bytes", 0) / (1024.0 * 1024.0)
                    clips_list[idx] = {
                        "track": t_name, "path": fp, "meta": m,
                        "fp24": fp24, "rms": rms_e, "pcm": pcm_i16,
                    }
                    tag_c = " [Cache]" if hit else ""
                    self.update_live_eta(
                        (done / total) * 0.62, t_job_start, done_mb, total_mb,
                        f"Giải mã PTS=0 & tách phổ 24 băng ({done}/{total}){tag_c}: {fp.name}"
                    )

            t_decode_elapsed = time.perf_counter() - t_decode_start
            no_audio_files = [c["path"].name for c in clips_list if c["fp24"] is None]
            if no_audio_files:
                self.add_log(f"  [Lưu ý] {len(no_audio_files)} file không có sóng âm hoặc im lặng: {', '.join(no_audio_files[:6])}")

            if cache_hits < total and self.pre_estimate and self.pre_estimate["decode_sec"] > 0.2:
                ratio = t_decode_elapsed / max(0.1, self.pre_estimate["decode_sec"])
                old_f = float(self.settings.get("hw_speed_factor", 1.0))
                self.settings["hw_speed_factor"] = round(max(0.35, min(3.0, 0.65 * old_f + 0.35 * (old_f * ratio))), 3)
                self._save_prefs()

            pre_cursor_by_track = {k: 0.0 for k in tracks_files}
            for c in clips_list:
                t_n = c["track"]
                c["pre_start_sec"] = pre_cursor_by_track[t_n]
                pre_cursor_by_track[t_n] += max(0.5, c["meta"]["duration"]) + 1.5

            # Chọn FPS phổ biến nhất trong các file Video của buổi quay
            vid_fps_list = [c["meta"]["fps"] for c in clips_list if c["meta"]["has_video"] and c["meta"]["fps"] > 0]
            if fps_choice == "Auto":
                if vid_fps_list:
                    preset_votes = [detect_best_fps_preset(f) for f in vid_fps_list]
                    fps_key = max(set(preset_votes), key=preset_votes.count)
                else:
                    fps_key = "59.94"
            else:
                fps_key = fps_choice
            _, _, exact_fps = FPS_PRESETS[fps_key]
            first_vid = next((c["meta"] for c in clips_list if c["meta"]["has_video"]), None)
            seq_w = first_vid["width"] if first_vid else 3840
            seq_h = first_vid["height"] if first_vid else 2160

            # --- GIAI DOAN 2: DOI CHIEU 24-BAND RFFT (100HZ) + KHOA PHA SONG AM 8KHZ GCC-PHAT ---
            t_match_start = time.perf_counter()
            if master_choice == AUTO_GRAPH_MASTER or master_choice not in tracks_files:
                pair_evals = solve_all_pairs_graph_sync_v62(
                    clips_list,
                    z_threshold=z_th,
                    progress_cb=lambda frac, anchor_name: self.update_live_eta(
                        0.62 + frac * 0.28, t_job_start, total_mb, total_mb,
                        f"Khớp phổ 24 băng + khóa pha 8kHz GCC-PHAT quanh trục: {anchor_name}"
                    ),
                )
            else:
                master_clips = [c for c in clips_list if c["track"] == master_choice]
                fp_pieces, rms_pieces, pcm_pieces = [], [], []
                cur_100 = 0
                gap_100 = int(2.0 * FP_SR)
                gap_8k = gap_100 * STFT_HOP

                for mc in master_clips:
                    mc["rec_start_ts"] = mc["meta"]["mtime"] - mc["meta"]["duration"]
                    mfp = mc["fp24"]
                    seg_100 = mfp.shape[1] if mfp is not None else max(1, int(round(mc["meta"]["duration"] * FP_SR)))
                    seg_8k = len(mc["pcm"]) if mc["pcm"] is not None else seg_100 * STFT_HOP
                    mc["synced"] = True
                    mc["sync_method"] = "audio"
                    mc["timeline_sec"] = cur_100 / float(FP_SR)
                    mc["z_score"] = 99.9
                    mc["phat_z"] = 99.9
                    mc["is_master"] = True

                    fp_pieces.append(mfp if mfp is not None else np.zeros((24, seg_100), dtype=np.float32))
                    fp_pieces.append(np.zeros((24, gap_100), dtype=np.float32))
                    rms_pieces.append(mc["rms"] if mc["rms"] is not None else np.zeros(seg_100, dtype=np.float32))
                    rms_pieces.append(np.zeros(gap_100, dtype=np.float32))
                    pcm_pieces.append(mc["pcm"] if mc["pcm"] is not None else np.zeros(seg_8k, dtype=np.int16))
                    pcm_pieces.append(np.zeros(gap_8k, dtype=np.int16))
                    cur_100 += seg_100 + gap_100

                full_fp = np.hstack(fp_pieces)
                full_rms = np.concatenate(rms_pieces)
                full_pcm = np.concatenate(pcm_pieces)

                slaves = [c for c in clips_list if c["track"] != master_choice]
                max_q = max((c["fp24"].shape[1] for c in slaves if c["fp24"] is not None), default=FP_SR)
                matcher = ProHybridAudioMatcher(full_fp, full_rms, full_pcm, max_q)
                pair_evals = len(slaves)

                for s_i, sc in enumerate(slaves, start=1):
                    sc["rec_start_ts"] = sc["meta"]["mtime"] - sc["meta"]["duration"]
                    self.update_live_eta(
                        0.62 + (s_i / max(1, len(slaves))) * 0.28, t_job_start, total_mb, total_mb,
                        f"Khóa pha 8kHz GCC-PHAT ({s_i}/{len(slaves)}): {sc['path'].name}"
                    )
                    if sc["fp24"] is None:
                        sc["synced"] = False
                        sc["sync_method"] = "unsynced"
                    else:
                        res = matcher.match(sc["fp24"], sc["rms"], sc["pcm"], z_threshold=z_th)
                        sc["synced"] = res["synced"]
                        sc["sync_method"] = "audio" if res["synced"] else "unsynced"
                        sc["timeline_sec"] = res["offset_sec"] if res["synced"] else 0.0
                        sc["z_score"] = res["z_score"]
                        sc["phat_z"] = res["phat_z"]
                        sc["is_master"] = False

                synced_offs = [c["timeline_sec"] for c in clips_list if c.get("synced")]
                min_off = min(synced_offs) if synced_offs else 0.0
                if min_off < 0:
                    for c in clips_list:
                        if c.get("synced"):
                            c["timeline_sec"] -= min_off

            chrono_placed = 0
            if broll_mode == "chrono_time":
                chrono_placed = place_unsynced_chronologically(clips_list)

            t_match_elapsed = time.perf_counter() - t_match_start
            self.add_log(
                f"  [Hiệu năng] Giải mã: {t_decode_elapsed:.2f}s (Cache: {cache_hits}/{total}) | Khớp 24-Band + 8kHz GCC-PHAT ({pair_evals} cặp): {t_match_elapsed:.2f}s"
            )

            # Xuat file WAV Stereo 15s nghe thu kiem chung pha (Kenh Trai = Anchor, Kenh Phai = Follower)
            preview_wav = proj / PREVIEW_WAV_NAME
            has_preview_wav = False
            try:
                has_preview_wav = export_stereo_sync_check_wav(preview_wav, clips_list)
                self.preview_wav_path = str(preview_wav) if has_preview_wav else ""
                if has_preview_wav:
                    self.add_log(f"  [Kiểm chứng âm thanh] Đã tạo file nghe thử Stereo 15s: {preview_wav.name} (Tai Trái: Mốc gốc | Tai Phải: Máy đã khớp)")
            except Exception:
                self.preview_wav_path = ""

            # --- GIAI DOAN 3: XEP TIMELINE SACH SE, CHONG LON XON & XUAT FCP7 XML ---
            synced_by_track = {k: [] for k in tracks_files}
            unsynced_by_track = {k: [] for k in tracks_files}
            report_rows = []
            audio_synced_count = 0
            unsynced_tail_count = 0

            seg_uid_counter = 0
            def next_seg_uid():
                nonlocal seg_uid_counter
                seg_uid_counter += 1
                return seg_uid_counter

            for c in clips_list:
                t_name = c["track"]
                cf = c["path"]
                c_meta = c["meta"]
                if c.get("synced"):
                    if c.get("sync_method") == "audio":
                        audio_synced_count += 1
                        tag = "TRỤC NEO GỐC" if c.get("is_master") else f"SynergyZ={c.get('z_score', 0.0):.1f} | PHAT-Z={c.get('phat_z', 0.0):.1f}"
                        self.add_log(f"  [KHỚP SÓNG ÂM] {t_name}/{cf.name} -> {c['timeline_sec']:+.4f}s ({tag})")
                    else:
                        self.add_log(f"  [ƯỚC TÍNH GIỜ QUAY] {t_name}/{cf.name} -> {c['timeline_sec']:+.3f}s")

                    st_f = max(0, int(round(c["timeline_sec"] * exact_fps)))
                    seq_dur_f = max(1, int(round(c_meta["duration"] * exact_fps)))
                    pre_s = c.get("pre_start_sec", 0.0)
                    synced_by_track[t_name].append({
                        "seg_uid": next_seg_uid(),
                        "meta": c_meta,
                        "start_frame": st_f,
                        "end_frame": st_f + seq_dur_f,
                        "in_sec": 0.0,
                        "out_sec": c_meta["duration"],
                        "pre_start_sec": pre_s,
                        "pre_end_sec": pre_s + c_meta["duration"],
                        "z_score": c.get("z_score", 0.0),
                        "phat_z": c.get("phat_z", 0.0),
                        "sync_method": c.get("sync_method", "audio"),
                        "is_master": c.get("is_master", False),
                        "is_unsynced": False,
                        "wf_thumb": make_waveform_thumb(c["rms"], 0.0, c_meta["duration"]),
                    })
                    report_rows.append({
                        "track": t_name, "file": cf.name, "synced": True,
                        "method": c.get("sync_method", "audio"),
                        "timeline_sec": round(float(c["timeline_sec"]), 4),
                        "z_score": round(float(c.get("z_score", 0.0)), 2),
                        "phat_z": round(float(c.get("phat_z", 0.0)), 2),
                    })
                else:
                    unsynced_tail_count += 1
                    unsynced_by_track[t_name].append(c)
                    self.add_log(f"  [KHÔNG KHỚP ÂM -> ĐẨY VỀ CUỐI] {t_name}/{cf.name} (Max Z={c.get('z_score', 0.0):.1f})")
                    report_rows.append({
                        "track": t_name, "file": cf.name, "synced": False,
                        "method": "tail_unsynced", "max_z": round(float(c.get("z_score", 0.0)), 2),
                    })

            lanes_by_folder = {}
            total_trimmed = 0
            for t_name in tracks_files.keys():
                f_clips = synced_by_track.get(t_name, [])
                if single_track_mode:
                    single_lane, trim_cnt = merge_single_track_no_overlap(f_clips, exact_fps)
                    total_trimmed += trim_cnt
                    lanes_by_folder[t_name] = [single_lane] if single_lane else []
                else:
                    lanes_by_folder[t_name] = allocate_non_overlapping_lanes(f_clips)

            if remove_gaps:
                all_lanes_flat = [ln for lns in lanes_by_folder.values() for ln in lns]
                closed = compact_timeline_empty_gaps(all_lanes_flat, max_gap_frames=int(round(10.0 * exact_fps)))
                if closed > 0:
                    self.add_log(f"  [Đóng khoảng trống] Đã thu gọn {closed} khoảng nghỉ trống > 10s.")

            max_synced_frame = max(
                [0] + [c["end_frame"] for lns in lanes_by_folder.values() for ln in lns for c in ln]
            )

            v_order, a_order = self.compute_sorted_orders()
            unsynced_all = [u for fname in tracks_files.keys() for u in unsynced_by_track.get(fname, [])]
            unsynced_zone_start_frame = None
            gap_before_tail = int(round(8.0 * exact_fps)) if max_synced_frame > 0 else 0
            tail_cursor = max_synced_frame + gap_before_tail

            if single_track_mode and unsynced_all:
                unsynced_zone_start_frame = max_synced_frame + (int(round(4.0 * exact_fps)) if max_synced_frame > 0 else 0)
                ordered_tail = v_order + [f for f in tracks_files.keys() if f not in v_order]
                for fname in ordered_tail:
                    u_list = unsynced_by_track.get(fname, [])
                    if not u_list:
                        continue
                    if not lanes_by_folder.get(fname):
                        lanes_by_folder[fname] = [[]]
                    target_lane = lanes_by_folder[fname][0]
                    for u in u_list:
                        seq_dur_f = max(1, int(round(u["meta"]["duration"] * exact_fps)))
                        st_tail = max(tail_cursor, (target_lane[-1]["end_frame"] + int(round(1.0 * exact_fps))) if target_lane else tail_cursor)
                        pre_s = u.get("pre_start_sec", 0.0)
                        target_lane.append({
                            "seg_uid": next_seg_uid(), "meta": u["meta"],
                            "start_frame": st_tail, "end_frame": st_tail + seq_dur_f,
                            "in_sec": 0.0, "out_sec": u["meta"]["duration"],
                            "pre_start_sec": pre_s, "pre_end_sec": pre_s + u["meta"]["duration"],
                            "sync_method": "tail", "is_unsynced": True,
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
                unsynced_zone_start_frame = max_synced_frame + (int(round(4.0 * exact_fps)) if max_synced_frame > 0 else 0)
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
                        "sync_method": "tail", "is_unsynced": True,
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

            self.update_live_eta(0.95, t_job_start, total_mb, total_mb, "Đang ghi file Timeline XML chuẩn Resolve & Premiere...")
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

            total_elapsed_sec = round(time.perf_counter() - t_job_start, 2)
            report_payload = {
                "engine": APP_VERSION,
                "project": proj.name,
                "actual_sync_time_sec": total_elapsed_sec,
                "estimated_sync_time_sec": est_init,
                "audio_synced_clips": audio_synced_count,
                "chrono_placed_clips": chrono_placed,
                "unsynced_tail_clips": unsynced_tail_count,
                "total_clips": total,
                "preview_check_wav": preview_wav.name if has_preview_wav else None,
                "clips": report_rows,
            }
            (proj / "Sync_Analysis_Report.json").write_text(json.dumps(report_payload, ensure_ascii=False, indent=2), encoding="utf-8")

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
                            "phat_z": round(float(c.get("phat_z", 0.0)), 1),
                            "sync_method": c.get("sync_method", "audio"),
                            "trimmed": bool(c.get("trimmed_overlap", False)),
                            "is_master": bool(c.get("is_master", False)),
                            "is_unsynced": bool(c.get("is_unsynced", False)),
                            "wf": c.get("wf_thumb", []),
                        })
                    out.append({
                        "code": code, "folder": tr["folder"], "role_short": tr["role_short"],
                        "stroke": tr["stroke"], "fill": tr["fill"], "wave": tr["wave"],
                        "text": tr["text"], "badge": tr["badge"],
                        "is_muted": bool(tr["is_muted"]), "clips": clips_js,
                    })
                return out

            ui_v = pack_ui_tracks(video_tracks_xml, "V")
            ui_a = pack_ui_tracks(audio_tracks_xml, "A")

            result_payload = {
                "exported_files": exported,
                "synced_count": audio_synced_count + chrono_placed,
                "audio_synced_count": audio_synced_count,
                "chrono_count": chrono_placed,
                "unsynced_tail_count": unsynced_tail_count,
                "total_count": total,
                "trimmed_count": total_trimmed,
                "actual_time_sec": total_elapsed_sec,
                "estimated_time_sec": est_init,
                "has_preview_wav": has_preview_wav,
                "v_tracks": ui_v,
                "a_tracks": ui_a,
                "total_sec": round(total_sec_ui, 3),
                "unsynced_sec": round(unsynced_sec_ui, 3) if unsynced_sec_ui is not None else None,
                "fps_key": fps_key,
                "resolution": f"{seq_w}x{seq_h}",
            }

            with self.lock:
                self.last_export_dir = str(proj)
                self.last_result = result_payload
                self.progress = 1.0
                self.elapsed_sec = total_elapsed_sec
                self.eta_sec = 0.0
                self.status_text = (
                    f"Hoàn tất trong {total_elapsed_sec:.2f}s! Khớp sóng âm {audio_synced_count}/{total} clip "
                    f"({len(ui_v)}V • {len(ui_a)}A) — Xuất {', '.join(exported)}"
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

_PASTEL_HTML_B64 = (
    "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"
)
PASTEL_BENTO_HTML = zlib.decompress(base64.b64decode(_PASTEL_HTML_B64)).decode("utf-8")

# ==============================================================================
# 8. LOCAL HTTP SERVER (HO TRO NGHE THU WAV STEREO 15S), CLI & CUA SO WEBVIEW2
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
                    "elapsed_sec": BACKEND.elapsed_sec,
                    "eta_sec": BACKEND.eta_sec,
                    "speed_mb_s": BACKEND.speed_mb_s,
                    "status_text": BACKEND.status_text,
                    "logs": list(BACKEND.log_lines[-150:]),
                    "result": BACKEND.last_result,
                }
            self._send_json(payload)
        elif parsed.path == "/api/preview_wav":
            wav_p = Path(BACKEND.preview_wav_path) if BACKEND.preview_wav_path else None
            if wav_p and wav_p.is_file():
                raw = wav_p.read_bytes()
                self.send_response(200)
                self.send_header("Content-Type", "audio/wav")
                self.send_header("Content-Length", str(len(raw)))
                self.send_header("Cache-Control", "no-store")
                self.end_headers()
                self.wfile.write(raw)
            else:
                self._send_json({"error": "No preview wav"}, 404)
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
            for k in ("nle", "fps", "track_layout", "broll_mode", "remove_gaps", "scratch_mode", "z_thresh"):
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
    threading.Thread(target=server.serve_forever, daemon=True).start()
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
                subprocess.Popen([str(exe), f"--app={url}", "--window-size=1260,860"]).wait()
                return
    webbrowser.open(url)
    threading.Event().wait()


def run_cli_headless(folder_arg: str):
    print(f"=== AudioSync Pro {APP_VERSION} (CLI Direct Mode) ===")
    loaded = BACKEND.load_project_path(folder_arg)
    if not loaded.get("ok"):
        print("LOI:", loaded.get("error"))
        sys.exit(1)
    est = loaded["state"].get("estimate") or {}
    print(f"Thoi gian Sync uoc tinh: {est.get('estimated_label', '--')}")
    res = BACKEND.start_sync_job(blocking=True)
    for ln in BACKEND.log_lines:
        print(ln)
    if not res.get("ok"):
        print("LOI:", BACKEND.status_text)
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
                win_title, url=app_url, width=1260, height=860,
                min_size=(1000, 720), background_color="#F4F6FB"
            )
            BACKEND.main_window = win
            webview.start()
            return
        except Exception:
            pass
    launch_edge_app_fallback(app_url)


if __name__ == "__main__":
    main()

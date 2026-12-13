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
# 1. CAU HINH HE THONG & LOI DSP v6.0 (20-BAND LOG-SPECTRAL + 8KHZ RAW GCC-PHAT)
# ==============================================================================
APP_VERSION = "v6.0 True 8kHz GCC-PHAT"
PREFS_FILE = Path.home() / ".audiosync_pro_v6_prefs.json"

RAW_SR = 8000
STFT_NPERSEG = 256
STFT_HOP = 80
STFT_NOVERLAP = STFT_NPERSEG - STFT_HOP  # 176 -> 100 Hz (10ms/frame, 129 freq bins)
FP_SR = RAW_SR // STFT_HOP               # 100 Hz
PPRO_TICKS_PER_SEC = 254016000000

VIDEO_EXTS = {".mp4", ".mov", ".mxf", ".mkv", ".avi", ".mts", ".m2ts", ".webm"}
AUDIO_EXTS = {".wav", ".mp3", ".m4a", ".aac", ".flac", ".aif", ".aiff", ".ogg"}
MEDIA_EXTS = VIDEO_EXTS | AUDIO_EXTS

FP_CACHE_DIRNAME = ".audiosync_cache_v6"
IGNORE_DIRS = {
    FP_CACHE_DIRNAME, ".audiosync_cache_v5", ".spectral_cache_v4",
    "_DriftFixed_Audio", ".git", "__pycache__", "build", "dist"
}

AUTO_GRAPH_MASTER = "__AUTO_GRAPH__"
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
        "label": "Mic cai ao / Wireless", "short": "MIC CAI AO",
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
        "label": "May chinh (Cam A)", "short": "CAM CHINH",
        "v_prio": 10, "a_prio": 80,
        "v_color_res": "Blue", "a_color_res": "Tan",
        "v_color_ppro": "Cerulean", "a_color_ppro": "Tan",
        "stroke": "#3B82F6", "fill": "#DBEAFE", "wave": "#60A5FA", "text": "#1E40AF", "badge": "#BFDBFE",
        "default_audio": "mute",
    },
    "CAM_SUB": {
        "label": "May phu (Cam B/C)", "short": "CAM PHU",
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


def _build_log_filterbank_20(n_fft_bins: int = 129, sr: int = 8000, n_bands: int = 20,
                             fmin: float = 150.0, fmax: float = 3850.0) -> np.ndarray:
    freqs = np.linspace(0.0, sr / 2.0, n_fft_bins)
    edges = np.geomspace(fmin, fmax, n_bands + 2)
    fb = np.zeros((n_bands, n_fft_bins), dtype=np.float32)
    for b in range(n_bands):
        fl, fc, fr = edges[b], edges[b + 1], edges[b + 2]
        left = (freqs - fl) / max(1e-6, fc - fl)
        right = (fr - freqs) / max(1e-6, fr - fc)
        tri = np.maximum(0.0, np.minimum(left, right))
        s = float(np.sum(tri))
        if s > 0:
            fb[b] = tri / s
    return fb


LOG_FB_20 = _build_log_filterbank_20()


# ==============================================================================
# 2. UOC TINH THOI GIAN SYNC & QUET TRACK THONG MINH (HO TRO CA THU MUC PHANG)
# ==============================================================================
def format_eta_vn(seconds: float) -> str:
    seconds = max(0.0, float(seconds))
    if seconds < 1.0:
        return "< 1 giay"
    if seconds < 60.0:
        return f"~{seconds:.1f} giay"
    mins = int(seconds // 60)
    secs = int(round(seconds % 60))
    return f"~{mins} phut {secs:02d} giay"


def cache_key_for_file(path: Path, st_stat=None) -> str:
    st = st_stat or path.stat()
    sig = f"v6|{path.resolve()}|{st.st_size}|{st.st_mtime_ns}"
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
    est_pairs = total_files * min(6, max(1, n_tracks - 1))
    match_sec = 0.12 + est_pairs * 0.022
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


def auto_discover_tracks(root_dir: Path) -> dict:
    # Quet ca thu muc con lan file media nam ngay o thu muc goc (khong bao gio bo sot Master WAV o ngoai!)
    subdirs = sorted([
        d for d in root_dir.iterdir()
        if d.is_dir() and d.name not in IGNORE_DIRS and not d.name.startswith(".")
    ])
    tracks = {}
    for d in subdirs:
        files = sorted(
            [
                f for f in d.rglob("*")
                if f.is_file() and f.suffix.lower() in MEDIA_EXTS
                and not any(p in IGNORE_DIRS or p.startswith(".") for p in f.relative_to(root_dir).parts)
                and not f.name.startswith("Sync_Check_Preview")
            ],
            key=lambda x: x.stat().st_mtime
        )
        if files:
            tracks[d.name] = files

    direct_files = sorted(
        [
            f for f in root_dir.iterdir()
            if f.is_file() and f.suffix.lower() in MEDIA_EXTS
            and not f.name.startswith("Sync_Check_Preview")
        ],
        key=lambda x: x.stat().st_mtime
    )

    if tracks:
        # Neu co thu muc con NHUNG van co file Master Audio / Video nam le o thu muc cha -> Giu day du!
        for fp in direct_files:
            is_aud = fp.suffix.lower() in AUDIO_EXTS
            t_key = f"00_Audio_{fp.stem}" if is_aud else f"00_Video_{fp.stem}"
            tracks[t_key] = [fp]
        return tracks

    # Thu muc phang (khong chia folder may): Tach moi file thanh 1 nhanh doc lap de Cam1.mp4, Cam2.mp4, Audio.wav
    # luon duoc so khop song am cheo voi nhau 100%, khong bi gom nham chung 1 track!
    for idx, fp in enumerate(direct_files, start=1):
        is_aud = fp.suffix.lower() in AUDIO_EXTS
        prefix = "Audio" if is_aud else "Cam"
        tracks[f"{idx:02d}_{prefix}_{fp.stem[:22]}"] = [fp]
    return tracks


def classify_device_folder(folder_name: str, has_video_files: bool) -> tuple:
    clean_ascii = strip_vn_accents(folder_name).lower()
    slug = re.sub(r"[^a-z0-9]+", "_", clean_ascii).strip("_")
    tokens = set(slug.split("_")) if slug else set()

    if not has_video_files:
        mixer_tokens = {"mixer", "mix", "soundboard", "board", "console", "line", "lineout", "pa", "foh", "banmix", "zoom", "master", "music", "beat", "song"}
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
# 3. GIAI MA SINGLE-PASS LOCK PTS=0 & TRICH XUAT VAN TAY 20 BANG TAN + PCM 8KHZ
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
                if target_len < int(0.8 * RAW_SR):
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
            m_res = re.search(r"\b([1-9]\d{2,4})x([1-9]\d{2,4})\b", line)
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
    if samples_8k is None or len(samples_8k) < int(0.8 * RAW_SR):
        return None, None, None
    if float(np.max(np.abs(samples_8k))) < 1e-5:
        return None, None, None

    _, _, zxx = stft(
        samples_8k, fs=RAW_SR, nperseg=STFT_NPERSEG, noverlap=STFT_NOVERLAP,
        boundary="zeros", padded=True
    )
    mag = np.abs(zxx)
    if mag.shape[1] < int(0.8 * FP_SR):
        return None, None, None

    bands = LOG_FB_20 @ mag  # (20, T_100hz)
    p90 = np.percentile(bands, 90, axis=1, keepdims=True)
    scale = np.maximum(p90, np.max(bands, axis=1, keepdims=True) * 0.05) + 1e-7
    log_b = np.log1p((bands / scale) * 8.0)

    win_t = max(5, int(0.5 * FP_SR))
    mod_zm = log_b - uniform_filter1d(log_b, size=win_t, axis=1)
    # Khu mau EQ mic & nhip trong bang thong rong de giu ro giai dieu / formant giong noi
    spec_contrast = mod_zm - np.mean(mod_zm, axis=0, keepdims=True) * 0.65

    onset = np.pad(np.maximum(0.0, log_b[:, 1:] - log_b[:, :-1]), ((0, 0), (1, 0)), mode="edge")
    onset_zm = onset - uniform_filter1d(onset, size=win_t, axis=1)

    s_std = np.std(spec_contrast, axis=1, keepdims=True) + 1e-7
    o_std = np.std(onset_zm, axis=1, keepdims=True) + 1e-7

    fp_20 = (0.70 * (spec_contrast / s_std) + 0.70 * (onset_zm / o_std)).astype(np.float32)
    rms_100 = np.mean(log_b, axis=0).astype(np.float32)

    pk = float(np.max(np.abs(samples_8k))) + 1e-9
    pcm_i16 = np.clip((samples_8k / pk) * 32767.0, -32768, 32767).astype(np.int16)
    return fp_20, rms_100, pcm_i16


def decode_and_fingerprint_v6(path: Path, cache_root: Path):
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
                fp20 = npz["fp20"].astype(np.float32) if has_fp else None
                rms = npz["rms"].astype(np.float32) if has_fp else None
                pcm = npz["pcm"] if has_fp else None
                return meta, fp20, rms, pcm, True
        except Exception:
            pass

    wav_meta, wav_pcm = _try_fast_native_wav_read(path)
    if wav_meta is not None:
        fp20, rms, pcm = extract_pro_features_from_pcm(wav_pcm)
        meta = wav_meta
    else:
        # aresample=async=1:first_pts=0 ep mau am thanh 0 khop tuyet doi voi PTS=0.000s cua khung hinh Video dau tien!
        cmd = [
            FFMPEG_BIN, "-hide_banner", "-nostats", "-nostdin", "-threads", "1",
            "-i", str(path),
            "-vn", "-ac", "1", "-ar", str(RAW_SR),
            "-af", "aresample=async=1:first_pts=0,highpass=f=150,lowpass=f=3850",
            "-f", "f32le", "pipe:1"
        ]
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, creationflags=WIN_NO_WINDOW)
        stderr_txt = proc.stderr.decode("utf-8", errors="replace") if proc.stderr else ""
        meta = _parse_ffmpeg_stderr_metadata(stderr_txt, path, st_stat)

        if meta["duration"] <= 0.0 or (meta["has_video"] and meta["fps"] <= 0.0):
            meta = probe_media_fallback(path, st_stat)

        if proc.stdout and len(proc.stdout) >= int(0.8 * RAW_SR) * 4:
            meta["has_audio"] = True
            samples_8k = np.frombuffer(proc.stdout, dtype=np.float32)
            if meta["duration"] <= 0.0:
                meta["duration"] = len(samples_8k) / float(RAW_SR)
            fp20, rms, pcm = extract_pro_features_from_pcm(samples_8k)
        else:
            fp20, rms, pcm = None, None, None

    try:
        cache_root.mkdir(parents=True, exist_ok=True)
        meta_ser = {k: v for k, v in meta.items() if k != "path"}
        if fp20 is not None and rms is not None and pcm is not None:
            np.savez_compressed(
                str(cache_file),
                meta_json=json.dumps(meta_ser),
                has_fp=True,
                fp20=fp20.astype(np.float16),
                rms=rms.astype(np.float16),
                pcm=pcm,
            )
        else:
            np.savez_compressed(str(cache_file), meta_json=json.dumps(meta_ser), has_fp=False)
    except Exception:
        pass

    return meta, fp20, rms, pcm, False


# ==============================================================================
# 4. DONG CO KHOP LAI 2 TANG: 20-BAND RFFT (100HZ) -> RAW WAVEFORM GCC-PHAT (8KHZ)
# ==============================================================================
def verify_and_refine_gcc_phat_8k(ref_pcm_i16: np.ndarray, qry_pcm_i16: np.ndarray,
                                  ref_rms100: np.ndarray, qry_rms100: np.ndarray,
                                  cand_offset_sec: float, search_tol_sec: float = 0.24) -> tuple:
    if ref_pcm_i16 is None or qry_pcm_i16 is None:
        return cand_offset_sec, 0.0

    n_ref = len(ref_pcm_i16)
    n_qry = len(qry_pcm_i16)
    off_samples = int(round(cand_offset_sec * RAW_SR))

    # Tinh chinh xac vung giao nhau thuc te [ov_r_start, ov_r_end) cho tung ung vien!
    ov_r_start = max(0, off_samples)
    ov_r_end = min(n_ref, off_samples + n_qry)
    ov_len = ov_r_end - ov_r_start
    if ov_len < int(0.75 * RAW_SR):
        return cand_offset_sec, 0.0

    win_samples = min(ov_len, int(18.0 * RAW_SR))
    slice_starts = [ov_r_start]

    if ov_len > win_samples and ref_rms100 is not None and qry_rms100 is not None:
        r100_s = max(0, ov_r_start // STFT_HOP)
        r100_e = min(len(ref_rms100), ov_r_end // STFT_HOP)
        q100_s = max(0, (ov_r_start - off_samples) // STFT_HOP)
        n_100 = min(r100_e - r100_s, len(qry_rms100) - q100_s)
        w100 = max(8, win_samples // STFT_HOP)
        if n_100 > w100:
            joint_act = ref_rms100[r100_s:r100_s + n_100] * qry_rms100[q100_s:q100_s + n_100]
            sm_act = uniform_filter1d(joint_act, size=w100)
            best_c = r100_s + int(np.argmax(sm_act))
            s1 = max(ov_r_start, min(ov_r_end - win_samples, best_c * STFT_HOP - win_samples // 2))
            s_mid = ov_r_start + (ov_len - win_samples) // 2
            slice_starts = [s1] if abs(s1 - s_mid) < RAW_SR * 4 else [s1, s_mid]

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
        band_mask = (freqs >= 160.0) & (freqs <= 3850.0)
        if not np.any(band_mask):
            continue

        cross = r_spec * np.conj(q_spec)
        mag = np.abs(cross)
        nf_floor = float(np.percentile(mag[band_mask], 35)) + 1e-12
        phat = np.where(band_mask, cross / (np.power(mag, 0.78) + 0.12 * nf_floor), 0.0)

        cc = irfft(phat, n=n_fft)
        exp_lag = sl_r_s - r_pad_s
        min_l = max(0, exp_lag - tol_samples)
        max_l = min(len(ref_seg) - 1, exp_lag + tol_samples)
        if max_l <= min_l + 4:
            continue

        search_cc = cc[min_l:max_l + 1]
        pk_i = int(np.argmax(search_cc))
        pk_v = float(search_cc[pk_i])

        bg_mask = np.ones(len(search_cc), dtype=bool)
        bg_mask[max(0, pk_i - 16):min(len(search_cc), pk_i + 17)] = False
        bg_vals = search_cc[bg_mask] if int(np.sum(bg_mask)) > 20 else search_cc
        phat_z = (pk_v - float(np.mean(bg_vals))) / (float(np.std(bg_vals)) + 1e-12)

        exact_rel = float(pk_i)
        if 0 < pk_i < len(search_cc) - 1:
            y0, y1, y2 = float(search_cc[pk_i - 1]), pk_v, float(search_cc[pk_i + 1])
            d = y0 - 2.0 * y1 + y2
            if abs(d) > 1e-12:
                exact_rel += float(np.clip(0.5 * (y0 - y2) / d, -1.0, 1.0))

        ref_sec = ((r_pad_s + min_l + exact_rel) - sl_q_s) / float(RAW_SR)
        if phat_z > best_phat_z:
            best_phat_z = phat_z
            best_refined_sec = ref_sec

    return best_refined_sec, best_phat_z


class ProHybridAudioMatcher:
    def __init__(self, ref_fp20: np.ndarray, ref_rms100: np.ndarray, ref_pcm_i16: np.ndarray, max_qry_len: int):
        self.ref_fp = ref_fp20
        self.ref_rms = ref_rms100
        self.ref_pcm = ref_pcm_i16
        self.n_len = ref_fp20.shape[1]
        self.fft_len = next_fast_len(self.n_len + max(1, max_qry_len) - 1)
        self.ref_rfft = rfft(ref_fp20.astype(np.float32), n=self.fft_len, axis=1)
        self.ref_csum = np.concatenate(([0.0], np.cumsum(np.sum(ref_fp20.astype(np.float64) ** 2, axis=0))))
        self.mean_pwr = self.ref_csum[-1] / max(1, self.n_len)

    def match(self, qry_fp20: np.ndarray, qry_rms100: np.ndarray, qry_pcm_i16: np.ndarray,
              z_threshold: float = 6.5, top_k: int = 8) -> dict:
        l_len = qry_fp20.shape[1]
        n_len = self.n_len
        if n_len < int(0.75 * FP_SR) or l_len < int(0.75 * FP_SR):
            return {"synced": False, "offset_sec": 0.0, "z_score": 0.0, "phat_z": 0.0}

        full_len = n_len + l_len - 1
        if full_len <= self.fft_len:
            q_rfft = rfft(qry_fp20[:, ::-1].astype(np.float32), n=self.fft_len, axis=1)
            corr = irfft(np.sum(self.ref_rfft * q_rfft, axis=0), n=self.fft_len)[:full_len]
        else:
            fl = next_fast_len(full_len)
            corr = irfft(
                np.sum(rfft(self.ref_fp.astype(np.float32), n=fl, axis=1) * rfft(qry_fp20[:, ::-1].astype(np.float32), n=fl, axis=1), axis=0),
                n=fl
            )[:full_len]

        offsets = np.arange(full_len) - (l_len - 1)
        m_s = np.maximum(0, offsets)
        m_e = np.minimum(n_len, offsets + l_len)
        c_s = np.maximum(0, -offsets)
        c_e = np.minimum(l_len, n_len - offsets)
        ov_len = m_e - m_s

        shorter = min(n_len, l_len)
        min_ov = max(int(0.75 * FP_SR), min(int(3.5 * FP_SR), shorter // 2))
        c_csum = np.concatenate(([0.0], np.cumsum(np.sum(qry_fp20.astype(np.float64) ** 2, axis=0))))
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
        guard = max(4, int(0.40 * FP_SR))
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
            # Diem hop luc nhan: Yeu cau khop dong thoi ca 20 bang tan giai dieu/loi thoai LAN pha song am 8kHz!
            synergy_z = max(0.0, c_z) * (1.0 + 0.45 * np.sqrt(max(0.0, phat_z)))
            is_valid = (
                (phat_z >= 6.0 and c_z >= 3.6 and r_ncc >= 0.07)
                or (phat_z >= 8.5 and r_ncc >= 0.05)
                or (synergy_z >= z_threshold * 1.8 and phat_z >= 4.8 and r_ncc >= 0.14)
                or (c_z >= max(z_threshold + 2.5, 9.5) and r_ncc >= 0.22)
            )
            if is_valid:
                if best is None or synergy_z > best["z_score"]:
                    best = {
                        "synced": True,
                        "offset_sec": fine_off,
                        "z_score": round(float(synergy_z), 2),
                        "phat_z": round(float(phat_z), 2),
                        "ncc": round(float(r_ncc), 3),
                    }

        if best is not None:
            return best
        return {"synced": False, "offset_sec": 0.0, "z_score": round(float(cands[0][1]), 2), "phat_z": 0.0}


def solve_all_pairs_graph_sync_v6(clips: list, z_threshold: float, progress_cb=None) -> int:
    audio_indices = [i for i, c in enumerate(clips) if c["fp20"] is not None]
    if not audio_indices:
        for c in clips:
            c["synced"] = False
        return 0

    # Sap xep thuan theo do dai am thanh giam dan: Clip dai nhat luon lam truc neo RFFT on dinh nhat!
    sorted_by_dur = sorted(
        audio_indices,
        key=lambda i: (-clips[i]["fp20"].shape[1], 0 if not clips[i]["meta"]["has_video"] else 1)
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

        # Tim tat ca cac clip o Track khac chua cung nhom lien thong voi u
        candidates_v = [
            v for v in sorted_by_dur[pos_u + 1:]
            if clips[v]["track"] != clips[u]["track"] and find_root(v) != find_root(u)
        ]
        if not candidates_v:
            continue

        if progress_cb:
            progress_cb((pos_u + 1) / float(max(1, total_anchors)), clips[u]["path"].name)

        max_q = max(clips[v]["fp20"].shape[1] for v in candidates_v)
        matcher = ProHybridAudioMatcher(clips[u]["fp20"], clips[u]["rms"], clips[u]["pcm"], max_q)

        for v in candidates_v:
            if find_root(v) == find_root(u):
                continue
            pair_evals += 1
            res = matcher.match(clips[v]["fp20"], clips[v]["rms"], clips[v]["pcm"], z_threshold=z_threshold)
            if res["synced"]:
                edges.append((res["z_score"], res["phat_z"], u, v, res["offset_sec"]))
                if res["phat_z"] >= 8.0 or res["z_score"] >= 16.0:
                    unite(u, v)

    # Giai Cay khung cuc dai Kruskal + BFS
    edges.sort(key=lambda e: -e[0])
    dsu_mst = {i: i for i in audio_indices}

    def mst_find(x):
        while dsu_mst[x] != x:
            dsu_mst[x] = dsu_mst[dsu_mst[x]]
            x = dsu_mst[x]
        return x

    adj = {i: [] for i in audio_indices}
    for z_sc, phat_z, u, v, off_uv in edges:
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

    # CHI NHUNG CUM CO >= 2 THIET BI KHOP SONG AM THAT VOI NHAU MOI DUOC COI LA SYNCED!
    # (Tru truong hop du an chi co duy nhat 1 track)
    all_tracks_count = len({clips[i]["track"] for i in audio_indices})
    synced_comps = [comp for comp in components if len(comp) >= 2 or all_tracks_count == 1]
    synced_comps.sort(key=lambda comp: min(clips[i]["meta"]["mtime"] - clips[i]["meta"]["duration"] for i in comp))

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


# ==============================================================================
# 5. GOP 1 MAY = 1 TRACK, XUAT WAV NGHE THU KIEM TRA & FCP7 XML CHUAN RESOLVE/PPRO
# ==============================================================================
def export_stereo_sync_check_wav(out_wav: Path, clips_list: list) -> bool:
    # Tao file WAV Stereo 15 giay (Kenh Trai = Anchor/Master, Kenh Phai = Cac may quay da khop)
    # de nguoi dung bam nghe thu kiem chung do khop pha ngay lap tuc!
    synced = [c for c in clips_list if c.get("synced") and c.get("pcm") is not None]
    if len(synced) < 2:
        return False

    anchors = [c for c in synced if c.get("is_master")]
    Followers = [c for c in synced if not c.get("is_master")]
    if not anchors or not Followers:
        anchors = [synced[0]]
        Followers = synced[1:]

    max_sec = max(c["timeline_sec"] + len(c["pcm"]) / float(RAW_SR) for c in synced)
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

    for c in Followers:
        s = max(0, int(round(c["timeline_sec"] * RAW_SR)))
        arr = c["pcm"].astype(np.float32) / 32768.0
        e = min(n_tot, s + len(arr))
        if e > s:
            right[s:e] += arr[:e - s]

    # Tim doan 15 giay co ca Kenh Trai va Kenh Phai cung phat to ro nhat!
    win = min(n_tot, 15 * RAW_SR)
    joint = uniform_filter1d(np.abs(left) * np.abs(right), size=max(100, RAW_SR))
    best_mid = int(np.argmax(joint))
    ws = max(0, min(n_tot - win, best_mid - win // 2))
    we = ws + win

    l_seg = left[ws:we]
    r_seg = right[ws:we]
    l_seg = l_seg / (float(np.max(np.abs(l_seg))) + 1e-6) * 0.85
    r_seg = r_seg / (float(np.max(np.abs(r_seg))) + 1e-6) * 0.85

    stereo = np.column_stack([l_seg, r_seg])
    pcm16 = np.clip(stereo * 32767.0, -32768, 32767).astype("<i2")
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
    uri =

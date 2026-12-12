import os
import re
import sys
import uuid
import json
import shutil
import unicodedata
import subprocess
from pathlib import Path
from collections import deque
from concurrent.futures import ThreadPoolExecutor, as_completed
import xml.etree.ElementTree as ET
from xml.dom import minidom

import numpy as np
from scipy.fft import rfft, irfft, next_fast_len
from scipy.signal import stft, fftconvolve
from scipy.ndimage import uniform_filter1d

# ==============================================================================
# 1. CẤU HÌNH DSP & TỰ ĐỘNG TÌM FFMPEG TRÊN WINDOWS (KỂ CẢ WINGET)
# ==============================================================================
RAW_SR = 8000
NPERSEG = 64
NOVERLAP = 48
HOP = NPERSEG - NOVERLAP          # 16 mẫu
FEAT_SR = RAW_SR // HOP           # 500 Hz (độ mịn 2ms = 1/8 frame ở 60fps)
PPRO_TICKS_PER_SEC = 254016000000

VIDEO_EXTS = {".mp4", ".mov", ".mxf", ".mkv", ".avi", ".mts", ".m2ts"}
AUDIO_EXTS = {".wav", ".mp3", ".m4a", ".aac", ".flac", ".aif", ".aiff"}
MEDIA_EXTS = VIDEO_EXTS | AUDIO_EXTS
IGNORE_DIRS = {"_DriftFixed_Audio", ".git", "__pycache__", "build", "dist"}

WIN_NO_WINDOW = subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0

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


def discover_binary(name: str) -> str:
    """Tự động tìm ffmpeg/ffprobe trong bản đóng gói, PATH hoặc thư mục WinGet."""
    exe = f"{name}.exe" if sys.platform == "win32" else name
    if hasattr(sys, "_MEIPASS"):
        p = Path(sys._MEIPASS) / exe
        if p.is_file():
            return str(p)

    beside = Path(__file__).resolve().parent / exe
    if beside.is_file():
        return str(beside)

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


FFMPEG_BIN = discover_binary("ffmpeg")
FFPROBE_BIN = discover_binary("ffprobe")


# ==============================================================================
# 2. ĐỌC METADATA & TRÍCH XUẤT VÂN TAY PHỔ 3 BĂNG TẦN (SPECTRAL ONSET)
# ==============================================================================
def probe_media(path: Path) -> dict:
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
    info = {
        "path": path,
        "mtime": path.stat().st_mtime,
        "duration": 0.0,
        "has_video": False,
        "has_audio": False,
        "width": 1920,
        "height": 1080,
        "fps": 0.0,
        "channels": 2,
        "sample_rate": 48000,
    }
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


def extract_multiband_fingerprint(path: Path, has_audio: bool):
    """
    Trích xuất vân tay âm học 3 dải tần STFT @ 500Hz (2ms/mẫu):
      - Band 0 (250 - 750 Hz):   Âm cơ bản giọng nói (Fundamental Voice)
      - Band 1 (750 - 2125 Hz):  Formant nguyên âm & nhạc nền trung
      - Band 2 (2125 - 3875 Hz): Phụ âm bật, tiếng vỗ tay, tiếng clapperboard
    Kết hợp điều biên cục bộ (Modulation) + đạo hàm sườn lên (Onset Attack) kháng vang phòng.
    """
    if not has_audio:
        return None, None

    cmd = [
        FFMPEG_BIN, "-v", "error", "-nostdin",
        "-i", str(path),
        "-vn", "-ac", "1", "-ar", str(RAW_SR),
        "-af", "highpass=f=180,lowpass=f=3850",
        "-f", "f32le", "pipe:1"
    ]
    proc = subprocess.run(
        cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        creationflags=WIN_NO_WINDOW
    )
    if proc.returncode != 0 or not proc.stdout:
        return None, None

    samples = np.frombuffer(proc.stdout, dtype=np.float32)
    if len(samples) < RAW_SR:
        return None, None

    _, _, zxx = stft(
        samples, fs=RAW_SR, nperseg=NPERSEG, noverlap=NOVERLAP,
        boundary="zeros", padded=True
    )
    mag = np.abs(zxx)
    if mag.shape[1] < FEAT_SR:
        return None, None

    bands = np.vstack([
        np.mean(mag[2:6, :], axis=0),
        np.mean(mag[6:17, :], axis=0),
        np.mean(mag[17:31, :], axis=0),
    ])  # shape: (3, T)

    # Dùng phân vị 90% thay vì median để không bị bão hòa khi mic có Noise Gate im lặng >50% thời lượng
    p90 = np.percentile(bands, 90, axis=1, keepdims=True)
    scale = np.maximum(p90, np.max(bands, axis=1, keepdims=True) * 0.05) + 1e-7
    log_b = np.log1p((bands / scale) * 8.0)

    win_04s = max(5, int(0.4 * FEAT_SR))
    mod_zm = log_b - uniform_filter1d(log_b, size=win_04s, axis=1)

    sm = uniform_filter1d(log_b, size=6, axis=1)
    attack = np.pad(np.maximum(0.0, sm[:, 2:] - sm[:, :-2]), ((0, 0), (1, 1)), mode="edge")
    att_zm = attack - uniform_filter1d(attack, size=win_04s, axis=1)

    mod_std = np.std(mod_zm, axis=1, keepdims=True) + 1e-7
    att_std = np.std(att_zm, axis=1, keepdims=True) + 1e-7

    fp = (0.65 * (mod_zm / mod_std) + 0.85 * (att_zm / att_std)).astype(np.float32)
    broad_rms = np.mean(log_b, axis=0).astype(np.float32)
    return fp, broad_rms


# ==============================================================================
# 3. TƯƠNG QUAN CHÉO MIỀN TẦN SỐ & ĐO TRÔI XUNG NHỊP RANSAC (CLOCK DRIFT)
# ==============================================================================
class SpectralReferenceIndex:
    """Tiền tính toán RFFT cho clip dài để so khớp hàng chục clip khác chỉ với 1 phép IRFFT."""
    def __init__(self, ref_fp: np.ndarray, max_qry_len: int):
        self.ref_fp = ref_fp
        self.n_len = ref_fp.shape[1]
        self.fft_len = next_fast_len(self.n_len + max_qry_len - 1)
        self.ref_rfft = rfft(ref_fp.astype(np.float64), n=self.fft_len, axis=1)
        self.ref_csum = np.concatenate(([0.0], np.cumsum(np.sum(ref_fp.astype(np.float64) ** 2, axis=0))))
        self.mean_pwr = self.ref_csum[-1] / max(1, self.n_len)

    def match(self, qry_fp: np.ndarray, z_threshold: float = 7.5):
        """
        Tìm độ lệch thời gian delta = t_start(qry) - t_start(ref) (tính bằng giây).
        """
        l_len = qry_fp.shape[1]
        n_len = self.n_len
        if n_len < FEAT_SR or l_len < FEAT_SR:
            return None, 0.0, 0.0

        full_len = n_len + l_len - 1
        if full_len <= self.fft_len:
            q_rfft = rfft(qry_fp[:, ::-1].astype(np.float64), n=self.fft_len, axis=1)
            corr_total = irfft(np.sum(self.ref_rfft * q_rfft, axis=0), n=self.fft_len)[:full_len]
        else:
            f_len = next_fast_len(full_len)
            r_f = rfft(self.ref_fp.astype(np.float64), n=f_len, axis=1)
            q_f = rfft(qry_fp[:, ::-1].astype(np.float64), n=f_len, axis=1)
            corr_total = irfft(np.sum(r_f * q_f, axis=0), n=f_len)[:full_len]

        offsets = np.arange(full_len) - (l_len - 1)
        m_s = np.maximum(0, offsets)
        m_e = np.minimum(n_len, offsets + l_len)
        c_s = np.maximum(0, -offsets)
        c_e = np.minimum(l_len, n_len - offsets)
        ov_len = m_e - m_s

        min_ov = max(int(1.5 * FEAT_SR), min(int(4.0 * FEAT_SR), l_len // 2))
        c_csum = np.concatenate(([0.0], np.cumsum(np.sum(qry_fp.astype(np.float64) ** 2, axis=0))))
        m_energy = self.ref_csum[m_e] - self.ref_csum[m_s]
        c_energy = c_csum[c_e] - c_csum[c_s]
        mean_c_pwr = c_csum[-1] / max(1, l_len)

        # Chốt chặn năng lượng chống chia ~0 tại vùng im lặng cuối file
        valid = (
            (ov_len >= min_ov)
            & (m_energy >= 0.03 * self.mean_pwr * min_ov)
            & (c_energy >= 0.03 * mean_c_pwr * min_ov)
        )
        if not np.any(valid):
            return None, 0.0, 0.0

        denom = np.sqrt(np.maximum(1e-12, m_energy * c_energy))
        ncc = np.where(valid, np.clip(corr_total / denom, -1.0, 1.0), -2.0)

        best_idx = int(np.argmax(ncc))
        best_ncc = float(ncc[best_idx])
        v_scores = ncc[valid]
        z_score = (best_ncc - float(np.mean(v_scores))) / (float(np.std(v_scores)) + 1e-9)

        # Nội suy đỉnh Parabol dưới mẫu (~0.2ms)
        ref_idx = float(best_idx)
        if 0 < best_idx < len(ncc) - 1 and valid[best_idx - 1] and valid[best_idx + 1]:
            y0, y1, y2 = float(ncc[best_idx - 1]), float(ncc[best_idx]), float(ncc[best_idx + 1])
            d = y0 - 2.0 * y1 + y2
            if abs(d) > 1e-12:
                ref_idx += float(np.clip(0.5 * (y0 - y2) / d, -1.0, 1.0))

        offset_sec = (float(offsets[best_idx]) + (ref_idx - float(best_idx))) / FEAT_SR
        is_synced = (z_score >= z_threshold) and (best_ncc >= 0.09)
        return (offset_sec if is_synced else None), z_score, best_ncc


def match_pair_robust(ref_index: SpectralReferenceIndex, qry_fp: np.ndarray,
                      qry_rms: np.ndarray, z_threshold: float = 7.5,
                      min_drift_sec: float = 300.0) -> dict:
    """
    So khớp cặp Clip (Ref, Qry):
    - Nếu clip ngắn: chạy khớp phổ đa băng tần trực tiếp.
    - Nếu clip dài (>= 5 phút): lấy 4 đoạn neo 60s chống nhòe đỉnh do Clock Drift,
      sau đó trượt cửa sổ 45s + hồi quy RANSAC để đo chính xác độ trôi xung nhịp (ppm).
    """
    q_dur = qry_fp.shape[1] / FEAT_SR
    r_dur = ref_index.n_len / FEAT_SR

    if q_dur < min_drift_sec or r_dur < min_drift_sec:
        off, z_sc, ncc = ref_index.match(qry_fp, z_threshold)
        return {
            "synced": off is not None,
            "offset_sec": off if off is not None else 0.0,
            "z_score": z_sc,
            "ncc": ncc,
            "drift_slope": 0.0,
        }

    # Neo thô 60s chống nhòe đỉnh tương quan trên clip quay dài 45-120 phút
    anchor_len = min(qry_fp.shape[1], int(60.0 * FEAT_SR))
    best_anchor = None
    for fr in (0.12, 0.38, 0.62, 0.86):
        s_idx = int(round(fr * max(0, qry_fp.shape[1] - anchor_len)))
        sub_fp = qry_fp[:, s_idx:s_idx + anchor_len]
        m_off, z_sc, ncc = ref_index.match(sub_fp, z_threshold)
        if m_off is not None:
            t_start = s_idx / FEAT_SR
            base_off = m_off - t_start
            t_center = t_start + 30.0
            if best_anchor is None or z_sc > best_anchor[0]:
                best_anchor = (z_sc, ncc, base_off, t_center)

    if best_anchor is None:
        off, z_sc, ncc = ref_index.match(qry_fp, z_threshold)
        return {
            "synced": off is not None,
            "offset_sec": off if off is not None else 0.0,
            "z_score": z_sc,
            "ncc": ncc,
            "drift_slope": 0.0,
        }

    anchor_z, anchor_ncc, base_off, anchor_center = best_anchor

    # Trượt cửa sổ 45s dọc theo vùng chồng lấp để đo đường thẳng trôi xung nhịp RANSAC
    win_sec = 45.0
    win_len = int(win_sec * FEAT_SR)
    step_len = max(FEAT_SR, int(round(max(20.0, min(60.0, (q_dur - win_sec) / 40.0)) * FEAT_SR)))
    rms_med = float(np.median(qry_rms)) if qry_rms is not None else 1.0

    t_pts, off_pts, z_pts = [], [], []
    ref_fp = ref_index.ref_fp

    for c_s in range(0, qry_fp.shape[1] - win_len + 1, step_len):
        if qry_rms is not None and float(np.mean(qry_rms[c_s:c_s + win_len])) < 0.15 * rms_med:
            continue
        tau = c_s / FEAT_SR
        t_center = tau + win_sec * 0.5
        exp_r_s = int(round((base_off + tau) * FEAT_SR))
        margin = int(round((2.5 + 0.002 * abs(t_center - anchor_center)) * FEAT_SR))

        reg_s = max(0, exp_r_s - margin)
        reg_e = min(ref_fp.shape[1], exp_r_s + win_len + margin)
        if reg_e - reg_s < win_len + FEAT_SR:
            continue

        r_slice = ref_fp[:, reg_s:reg_e].astype(np.float64)
        w_slice = qry_fp[:, c_s:c_s + win_len].astype(np.float64)
        c_en = float(np.sum(w_slice ** 2))
        if c_en < 1e-6:
            continue

        corr = sum(fftconvolve(r_slice[b], w_slice[b, ::-1], mode="valid") for b in range(3))
        r_csum = np.concatenate(([0.0], np.cumsum(np.sum(r_slice ** 2, axis=0))))
        r_en = r_csum[win_len:] - r_csum[:-win_len]
        ncc_loc = corr / np.sqrt(np.maximum(1e-12, r_en * c_en))

        bk = int(np.argmax(ncc_loc))
        bn = float(ncc_loc[bk])
        lz = (bn - float(np.mean(ncc_loc))) / (float(np.std(ncc_loc)) + 1e-9)
        if lz >= 5.0 and bn >= 0.10:
            rk = float(bk)
            if 0 < bk < len(ncc_loc) - 1:
                y0, y1, y2 = float(ncc_loc[bk - 1]), float(ncc_loc[bk]), float(ncc_loc[bk + 1])
                d = y0 - 2.0 * y1 + y2
                if abs(d) > 1e-12:
                    rk += float(np.clip(0.5 * (y0 - y2) / d, -1.0, 1.0))
            t_pts.append(t_center)
            off_pts.append(((reg_s + rk) / FEAT_SR) - tau)
            z_pts.append(lz)

    if len(t_pts) >= 4 and (t_pts[-1] - t_pts[0]) >= 120.0:
        t_arr = np.array(t_pts, dtype=np.float64)
        o_arr = np.array(off_pts, dtype=np.float64)
        z_arr = np.array(z_pts, dtype=np.float64)
        span = float(t_arr[-1] - t_arr[0])

        best_mask, best_cnt = None, -1
        for i in range(len(t_arr) - 1):
            for j in range(i + 1, len(t_arr)):
                dt = float(t_arr[j] - t_arr[i])
                if dt < max(90.0, 0.25 * span):
                    continue
                slp = float(o_arr[j] - o_arr[i]) / dt
                if abs(slp) > 0.0025:
                    continue
                o0 = float(o_arr[i]) - slp * float(t_arr[i])
                mask = np.abs(o_arr - (o0 + slp * t_arr)) <= 0.016
                cnt = int(np.sum(mask))
                if cnt > best_cnt:
                    best_cnt = cnt
                    best_mask = mask

        if best_mask is not None and best_cnt >= max(4, int(0.4 * len(t_arr))):
            slp_ref, off0_ref = np.polyfit(t_arr[best_mask], o_arr[best_mask], 1, w=np.maximum(1.0, z_arr[best_mask]))
            return {
                "synced": True,
                "offset_sec": float(off0_ref),
                "z_score": anchor_z,
                "ncc": anchor_ncc,
                "drift_slope": float(slp_ref),
            }

    return {
        "synced": True,
        "offset_sec": base_off,
        "z_score": anchor_z,
        "ncc": anchor_ncc,
        "drift_slope": 0.0,
    }


# ==============================================================================
# 4. ĐỒNG BỘ ĐỒ THỊ PLURALEYES 4 (ALL-PAIRS GRAPH SYNC) & PHÂN TẦNG THIẾT BỊ
# ==============================================================================
def strip_vn(text: str) -> str:
    text = text.replace("đ", "d").replace("Đ", "D")
    return "".join(c for c in unicodedata.normalize("NFKD", text) if not unicodedata.combining(c))


def auto_discover_tracks(root_dir: Path) -> dict:
    """
    Hỗ trợ cả 2 kiểu tổ chức thư mục giống PluralEyes 4:
    1. Thư mục con theo từng máy (Mixer, Mic_DJI, Cam_A, Cam_B...)
    2. Tất cả file ném chung vào 1 thư mục phẳng -> Tự tách Track theo tiền tố tên file & loại media!
    """
    subdirs = sorted([d for d in root_dir.iterdir() if d.is_dir() and d.name not in IGNORE_DIRS])
    tracks = {}
    for d in subdirs:
        files = sorted(
            [f for f in d.rglob("*") if f.is_file() and f.suffix.lower() in MEDIA_EXTS],
            key=lambda x: x.stat().st_mtime
        )
        if files:
            tracks[d.name] = files

    if tracks:
        return tracks

    # Thư mục phẳng: tự gom nhóm theo tiền tố thiết bị (ZOOM, DJI, C00, MVI, DSC...)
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


def classify_track_role(folder_name: str, has_video: bool) -> tuple:
    slug = re.sub(r"[^a-z0-9]+", "_", strip_vn(folder_name).lower()).strip("_")
    tokens = set(slug.split("_")) if slug else set()

    if not has_video:
        if (tokens & {"mixer", "mix", "soundboard", "line", "banmix", "foh"}) or "ban_mix" in slug:
            return "MIXER", "clean", 10
        if (tokens & {"lav", "dji", "rode", "lark", "hollyland", "mc", "tx1", "tx2", "mic"}) or "cai_ao" in slug:
            return "LAV", "clean", 20
        return "AMBIENT_REC", "clean", 30

    if tokens & {"drone", "flycam", "mavic", "fpv"}:
        return "DRONE", "strip", 30

    keep_clean = bool(tokens & {"clean", "xlr", "giutieng"})
    a_state = "clean" if keep_clean else "mute"
    sub_cam = bool(tokens & {"camb", "camc", "cam2", "cam3", "phu", "gimbal", "can"}) or any(
        p in slug for p in ("cam_b", "cam_c", "cam_2", "cam_3", "may_b", "may_2", "may_phu")
    )
    if not sub_cam and (bool(tokens & {"cama", "cam1", "main", "chinh", "toan"}) or any(
        p in slug for p in ("cam_a", "cam_1", "may_a", "may_1", "may_chinh")
    )):
        return "CAM_MAIN", a_state, 10
    return "CAM_SUB", a_state, 20


def solve_pluraleyes_graph_sync(clips: list, z_threshold: float = 7.5) -> None:
    """
    Giải thuật Đồ thị Tương quan Toàn cục (All-Pairs Maximum Spanning Tree):
    - Xếp các clip có âm thanh theo thời lượng giảm dần để clip dài đóng vai trò trục neo phổ RFFT.
    - Tìm các cạnh khớp sóng âm tin cậy nhất (Z-Score cao nhất) nối các thiết bị khác nhau.
    - Duyệt BFS trên Cây khung cực đại để suy ra tọa độ Timecode toàn cục và hệ số Clock Drift của mọi clip.
    """
    audio_indices = [idx for idx, c in enumerate(clips) if c["fp"] is not None]
    if not audio_indices:
        for idx, c in enumerate(clips):
            c["synced"] = False
        return

    # Sắp xếp clip có âm thanh từ dài nhất xuống ngắn nhất (ưu tiên Recorder/Mixer/Master làm nút gốc RFFT)
    sorted_by_len = sorted(
        audio_indices,
        key=lambda i: (0 if not clips[i]["meta"]["has_video"] else 1, -clips[i]["fp"].shape[1])
    )
    max_len = max(clips[i]["fp"].shape[1] for i in audio_indices)

    # Xây chỉ mục RFFT cho các clip dài / clip gốc để đối chiếu chéo tốc độ cao
    edges = []  # (z_score, u, v, offset_u_to_v, drift_u_to_v)
    parent_dsu = {i: i for i in audio_indices}

    def find_root(x):
        while parent_dsu[x] != x:
            parent_dsu[x] = parent_dsu[parent_dsu[x]]
            x = parent_dsu[x]
        return x

    def union_nodes(a, b):
        ra, rb = find_root(a), find_root(b)
        if ra != rb:
            parent_dsu[rb] = ra
            return True
        return False

    # So khớp ưu tiên từ các clip trụ cột dài nhất sang toàn bộ các clip thiết bị khác
    for pos_u, u in enumerate(sorted_by_len):
        # Nếu toàn bộ đồ thị đã liên thông thành 1 khối duy nhất thì dừng sớm tiết kiệm thời gian!
        roots = {find_root(i) for i in audio_indices}
        if len(roots) <= 1:
            break

        u_clip = clips[u]
        candidates_v = [
            v for v in sorted_by_len[pos_u + 1:]
            if clips[v]["track"] != u_clip["track"] and find_root(v) != find_root(u)
        ]
        if not candidates_v:
            continue

        max_q = max(clips[v]["fp"].shape[1] for v in candidates_v)
        ref_idx = SpectralReferenceIndex(u_clip["fp"], max_q)

        for v in candidates_v:
            if find_root(v) == find_root(u):
                continue
            v_clip = clips[v]
            res = match_pair_robust(ref_idx, v_clip["fp"], v_clip["rms"], z_threshold=z_threshold)
            if res["synced"]:
                edges.append((res["z_score"], u, v, res["offset_sec"], res["drift_slope"]))
                # Nếu điểm khớp rất chắc chắn (Z >= 11), hợp nhất nhánh ngay lập tức để không phải quét dư thừa
                if res["z_score"] >= 11.0:
                    union_nodes(u, v)

    # Chạy Kruskal Maximum Spanning Tree trên toàn bộ cạnh thu được
    edges.sort(key=lambda e: -e[0])
    dsu_mst = {i: i for i in audio_indices}

    def mst_find(x):
        while dsu_mst[x] != x:
            dsu_mst[x] = dsu_mst[dsu_mst[x]]
            x = dsu_mst[x]
        return x

    adj = {i: [] for i in audio_indices}
    for z_sc, u, v, off_uv, slp_uv in edges:
        ru, rv = mst_find(u), mst_find(v)
        if ru != rv:
            dsu_mst[rv] = ru
            # t_v = t_u + off_uv ; drift_v approx drift_u + slp_uv
            adj[u].append((v, +off_uv, +slp_uv, z_sc))
            adj[v].append((u, -off_uv, -slp_uv, z_sc))

    # Tách các thành phần liên thông (mỗi thành phần liên thông >= 2 clip hoặc thuộc Track gốc là 1 Scene đã Sync)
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
        clips[start_node]["drift_slope"] = 0.0
        clips[start_node]["z_score"] = 99.9
        clips[start_node]["is_anchor"] = True

        while q:
            curr = q.popleft()
            comp.append(curr)
            for nxt, d_off, d_slp, edge_z in adj[curr]:
                if nxt not in visited:
                    visited.add(nxt)
                    clips[nxt]["rel_offset"] = clips[curr]["rel_offset"] + d_off
                    clips[nxt]["drift_slope"] = clips[curr]["drift_slope"] + d_slp
                    clips[nxt]["z_score"] = edge_z
                    clips[nxt]["is_anchor"] = False
                    q.append(nxt)
        components.append(comp)

    # Xếp các cụm Scene đã Sync nối tiếp nhau theo thứ tự thời gian quay thực tế (mtime)
    synced_comps = [
        comp for comp in components
        if len(comp) >= 2 or clips[comp[0]]["track"] == primary_track
    ]
    synced_comps.sort(key=lambda comp: min(clips[i]["meta"]["mtime"] for i in comp))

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
            max_end = max(max_end, c["timeline_sec"] + c["meta"]["duration"] * (1.0 + c["drift_slope"]))
            synced_set.add(i)
        scene_cursor = max_end + 3.0  # Khoảng nghỉ 3 giây giữa 2 bối cảnh quay độc lập

    for idx, c in enumerate(clips):
        if idx not in synced_set:
            c["synced"] = False
            c["timeline_sec"] = 0.0
            c["drift_slope"] = 0.0


# ==============================================================================
# 5. BÙ CLOCK DRIFT, GỘP GỌN "1 MÁY = 1 TRACK" & XUẤT XML RESOLVE / PREMIERE
# ==============================================================================
def resample_audio_drift_wav(src_path: Path, out_wav: Path, meta: dict, drift_slope: float) -> bool:
    """Co giãn chuẩn xác mẫu Float64 Cubic xuất WAV 24-bit cho máy ghi âm rời bị trôi nhịp."""
    out_wav.parent.mkdir(parents=True, exist_ok=True)
    stretch = 1.0 + drift_slope
    channels = max(1, min(8, int(meta.get("channels") or 2)))
    sr = int(meta.get("sample_rate") or 48000)
    if sr not in (44100, 48000, 88200, 96000):
        sr = 48000

    dec_cmd = [FFMPEG_BIN, "-v", "error", "-nostdin", "-i", str(src_path), "-vn", "-ac", str(channels), "-ar", str(sr), "-f", "f32le", "pipe:1"]
    enc_cmd = [FFMPEG_BIN, "-v", "error", "-y", "-f", "f32le", "-ar", str(sr), "-ac", str(channels), "-i", "pipe:0", "-c:a", "pcm_s24le", str(out_wav)]

    dec_p = subprocess.Popen(dec_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, creationflags=WIN_NO_WINDOW)
    enc_p = subprocess.Popen(enc_cmd, stdin=subprocess.PIPE, stderr=subprocess.PIPE, creationflags=WIN_NO_WINDOW)

    bpf = 4 * channels
    buf, g_off, tot_in, out_m = None, 0, 0, 0

    def flush_interp(eof: bool):
        nonlocal buf, g_off, out_m
        if buf is None or len(buf) < 4:
            return
        if eof:
            m_end = int(np.floor(float(max(0, tot_in - 1)) * stretch)) + 1
        else:
            upper = float(g_off + len(buf) - 2) - 1e-9
            if upper <= 0.0:
                return
            m_end = int(np.floor(upper * stretch)) + 1
            while m_end > out_m and ((m_end - 1) / stretch) >= upper:
                m_end -= 1
        if m_end <= out_m:
            return

        x = np.arange(out_m, m_end, dtype=np.float64) / stretch
        if eof:
            x = np.minimum(x, float(max(0, tot_in - 1)))
        fl_x = np.floor(x)
        idx1 = np.clip(fl_x.astype(np.int64) - g_off, 1, len(buf) - 3)
        f = (x - fl_x).astype(np.float32)[:, None]

        p0, p1, p2, p3 = buf[idx1 - 1], buf[idx1], buf[idx1 + 1], buf[idx1 + 2]
        f2 = f * f
        chunk = 0.5 * ((2.0 * p1) + (-p0 + p2) * f + (2.0 * p0 - 5.0 * p1 + 4.0 * p2 - p3) * f2 + (-p0 + 3.0 * p1 - 3.0 * p2 + p3) * (f2 * f))
        np.clip(chunk, -1.0, 1.0, out=chunk)
        enc_p.stdin.write(np.ascontiguousarray(chunk, dtype=np.float32).tobytes())
        out_m = m_end
        if not eof:
            drop = max(0, (int(np.floor(out_m / stretch)) - 1) - g_off)
            if drop > 0:
                buf = buf[drop:]
                g_off += drop

    try:
        while True:
            raw = dec_p.stdout.read(240000 * bpf)
            if not raw:
                break
            vb = (len(raw) // bpf) * bpf
            if vb == 0:
                break
            arr = np.frombuffer(raw[:vb], dtype=np.float32).reshape(-1, channels).copy()
            tot_in += len(arr)
            if buf is None:
                buf = np.vstack([arr[0:1], arr])
                g_off = -1
            else:
                buf = np.vstack([buf, arr])
            flush_interp(False)
        if buf is not None and tot_in > 0:
            buf = np.vstack([buf, buf[-1:], buf[-1:]])
            flush_interp(True)
        enc_p.stdin.close()
        dec_p.wait()
        enc_p.wait()
        return enc_p.returncode == 0 and out_wav.is_file()
    except Exception:
        dec_p.kill()
        enc_p.kill()
        return False


def build_microcut_segments(meta: dict, rms: np.ndarray, base_st_f: int,
                            seq_dur_f: int, slope: float, exact_fps: float, uid_fn) -> list:
    """Bù trôi xung nhịp trên clip Video dài bằng điểm cắt vi mô 1 frame tại đúng khoảng lặng lấy hơi."""
    n_drifts = int(abs(round(seq_dur_f * slope)))
    if n_drifts == 0 or abs(slope) < 1e-9:
        return [{"seg_uid": uid_fn(), "meta": meta, "start_frame": base_st_f, "end_frame": base_st_f + seq_dur_f, "in_sec": 0.0, "out_sec": meta["duration"]}]

    sm_rms = uniform_filter1d(rms, size=max(3, FEAT_SR // 4)) if rms is not None else None
    min_edge = int(round(8.0 * exact_fps))
    min_gap = int(round(5.0 * exact_fps))
    rad_sec = min(12.0, 0.35 / max(1e-6, abs(slope) * exact_fps))

    cuts = [0]
    for k in range(n_drifts):
        ideal_f = (k + 0.5) / abs(slope)
        if ideal_f <= min_edge or ideal_f >= (seq_dur_f - min_edge):
            continue
        chosen = int(round(ideal_f))
        if sm_rms is not None and len(sm_rms) > FEAT_SR:
            t_id = ideal_f / exact_fps
            i_s = max(0, int(round((t_id - rad_sec) * FEAT_SR)))
            i_e = min(len(sm_rms), int(round((t_id + rad_sec) * FEAT_SR)))
            if i_e - i_s > 5:
                q_idx = i_s + int(np.argmin(sm_rms[i_s:i_e]))
                cand = int(round((q_idx / FEAT_SR) * exact_fps))
                if min_edge < cand < (seq_dur_f - min_edge):
                    chosen = cand
        if chosen - cuts[-1] >= min_gap:
            cuts.append(chosen)
    cuts.append(seq_dur_f)

    if len(cuts) <= 2:
        return [{"seg_uid": uid_fn(), "meta": meta, "start_frame": base_st_f, "end_frame": base_st_f + seq_dur_f, "in_sec": 0.0, "out_sec": meta["duration"]}]

    m_segs = len(cuts) - 1
    deltas = [int(round(0.5 * (cuts[j] + cuts[j + 1]) * slope)) for j in range(m_segs)]
    segs = []
    for j in range(m_segs):
        st_f = max(0, base_st_f + cuts[j] + deltas[j])
        in_f = cuts[j]
        if j < m_segs - 1:
            nxt_st = max(st_f + 1, base_st_f + cuts[j + 1] + deltas[j + 1])
            out_f = min(seq_dur_f, in_f + (nxt_st - st_f))
        else:
            out_f = seq_dur_f
        dur_f = max(1, out_f - in_f)
        segs.append({
            "seg_uid": uid_fn(),
            "meta": meta,
            "start_frame": st_f,
            "end_frame": st_f + dur_f,
            "in_sec": in_f / exact_fps,
            "out_sec": min(meta["duration"], out_f / exact_fps),
        })
    return segs


def merge_single_track_no_overlap(clips: list, exact_fps: float) -> list:
    """Ép toàn bộ clip của 1 thiết bị nằm gọn trên đúng 1 Track duy nhất (tự cắt khít mép chồng)."""
    if not clips:
        return []
    ordered = sorted(clips, key=lambda c: (c["start_frame"], -(c["end_frame"] - c["start_frame"])))
    merged = []
    for raw_c in ordered:
        c = dict(raw_c)
        if c["end_frame"] <= c["start_frame"]:
            continue
        if not merged or c["start_frame"] >= merged[-1]["end_frame"]:
            merged.append(c)
            continue
        prev = merged[-1]
        if c["start_frame"] > prev["start_frame"]:
            new_dur_f = c["start_frame"] - prev["start_frame"]
            prev["end_frame"] = c["start_frame"]
            prev["out_sec"] = prev["in_sec"] + (new_dur_f / exact_fps)
            merged.append(c)
        elif c["end_frame"] > prev["end_frame"]:
            shift_f = prev["end_frame"] - c["start_frame"]
            c["start_frame"] = prev["end_frame"]
            c["in_sec"] += shift_f / exact_fps
            merged.append(c)
    return merged


def detect_best_fps_key(fps_val: float) -> str:
    if fps_val <= 0:
        return "59.94"
    return min(FPS_PRESETS.keys(), key=lambda k: abs(fps_val - FPS_PRESETS[k][2]))


def path_to_fcp_url(path: Path, target_nle: str) -> str:
    uri = path.resolve().as_uri()
    if uri.startswith("file:///"):
        uri = uri.replace("file:///", "file://localhost/", 1)
    if target_nle == "premiere":
        uri = re.sub(r"^file://localhost/([A-Za-z]):/", lambda m: f"file://localhost/{m.group(1)}%3a/", uri)
    return uri


def export_fcp7_xml(output_xml: Path, seq_name: str, fps_key: str,
                    seq_w: int, seq_h: int, video_tracks: list,
                    audio_tracks: list, total_frames: int, target_nle: str):
    is_ppro = (target_nle == "premiere")
    seq_tb, seq_ntsc, seq_exact_fps = FPS_PRESETS[fps_key]

    def add_rate(parent, tb: int, ntsc_flag: str):
        r = ET.SubElement(parent, "rate")
        ET.SubElement(r, "timebase").text = str(tb)
        ET.SubElement(r, "ntsc").text = ntsc_flag

    root = ET.Element("xmeml", version="4")
    seq = ET.SubElement(root, "sequence", id="sequence-1")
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

    file_reg, defined_files, link_groups = {}, set(), {}
    clip_counter = 1

    def add_clipitem(tr_el, c: dict, media_type: str, clip_en: bool,
                     xml_tr_idx: int, xml_c_idx: int, ppro_ch_type=None, src_ch=None):
        nonlocal clip_counter
        meta = c["meta"]
        key = str(meta["path"].resolve())
        if key not in file_reg:
            idx = len(file_reg) + 1
            file_reg[key] = (f"file-{idx}", f"masterclip-{idx}")
        fid, mid = file_reg[key]

        c_key = detect_best_fps_key(meta["fps"]) if (meta["has_video"] and meta["fps"] > 0) else fps_key
        c_tb, c_ntsc, c_exact = FPS_PRESETS[c_key]
        native_f = max(1, int(round(meta["duration"] * c_exact)))

        st_f = c["start_frame"]
        tl_f = max(1, c["end_frame"] - st_f)
        in_f = max(0, int(round(c["in_sec"] * c_exact)))
        seg_f = min(tl_f if c_key == fps_key else max(1, int(round((tl_f / seq_exact_fps) * c_exact))), max(1, native_f - in_f))
        if c_key == fps_key:
            tl_f = seg_f
        out_f = in_f + seg_f

        cid = f"clipitem-{clip_counter}"
        clip_counter += 1
        attrs = {"id": cid}
        if is_ppro and ppro_ch_type:
            attrs["premiereChannelType"] = ppro_ch_type

        ci = ET.SubElement(tr_el, "clipitem", **attrs)
        ET.SubElement(ci, "masterclipid").text = mid
        ET.SubElement(ci, "name").text = meta["path"].name
        ET.SubElement(ci, "enabled").text = "TRUE" if clip_en else "FALSE"
        ET.SubElement(ci, "duration").text = str(native_f)
        add_rate(ci, c_tb, c_ntsc)
        ET.SubElement(ci, "start").text = str(st_f)
        ET.SubElement(ci, "end").text = str(st_f + tl_f)
        ET.SubElement(ci, "in").text = str(in_f)
        ET.SubElement(ci, "out").text = str(out_f)

        if is_ppro:
            ET.SubElement(ci, "pproTicksIn").text = str(int(round((in_f / c_exact) * PPRO_TICKS_PER_SEC)))
            ET.SubElement(ci, "pproTicksOut").text = str(int(round((out_f / c_exact) * PPRO_TICKS_PER_SEC)))

        if fid in defined_files:
            ET.SubElement(ci, "file", id=fid)
        else:
            defined_files.add(fid)
            f_el = ET.SubElement(ci, "file", id=fid)
            ET.SubElement(f_el, "name").text = meta["path"].name
            ET.SubElement(f_el, "pathurl").text = path_to_fcp_url(meta["path"], target_nle)
            add_rate(f_el, c_tb, c_ntsc)
            ET.SubElement(f_el, "duration").text = str(native_f)
            fm = ET.SubElement(f_el, "media")
            if meta["has_video"]:
                ve = ET.SubElement(fm, "video")
                sc = ET.SubElement(ve, "samplecharacteristics")
                add_rate(sc, c_tb, c_ntsc)
                ET.SubElement(sc, "width").text = str(meta["width"])
                ET.SubElement(sc, "height").text = str(meta["height"])
            if meta["has_audio"]:
                ae = ET.SubElement(fm, "audio")
                sc = ET.SubElement(ae, "samplecharacteristics")
                ET.SubElement(sc, "depth").text = "16" if is_ppro else "24"
                ET.SubElement(sc, "samplerate").text = str(meta["sample_rate"])
                ET.SubElement(ae, "channelcount").text = str(meta["channels"])

        if media_type == "audio" and src_ch is not None:
            st_el = ET.SubElement(ci, "sourcetrack")
            ET.SubElement(st_el, "mediatype").text = "audio"
            ET.SubElement(st_el, "trackindex").text = str(src_ch)

        if is_ppro and c.get("seg_uid") is not None:
            link_groups.setdefault(c["seg_uid"], []).append({
                "el": ci, "id": cid, "mediatype": media_type,
                "trackindex": xml_tr_idx, "clipindex": xml_c_idx
            })

    vid_sec = ET.SubElement(media, "video")
    v_sc = ET.SubElement(ET.SubElement(vid_sec, "format"), "samplecharacteristics")
    add_rate(v_sc, seq_tb, seq_ntsc)
    ET.SubElement(v_sc, "width").text = str(seq_w)
    ET.SubElement(v_sc, "height").text = str(seq_h)
    ET.SubElement(v_sc, "pixelaspectratio").text = "square"

    for v_idx, tr in enumerate(video_tracks, start=1):
        tr_el = ET.SubElement(vid_sec, "track")
        for c_i, c in enumerate(tr["clips"], start=1):
            add_clipitem(tr_el, c, "video", True, v_idx, c_i)
        ET.SubElement(tr_el, "enabled").text = "TRUE"
        ET.SubElement(tr_el, "locked").text = "FALSE"
        ET.SubElement(tr_el, "MZ.TrackName").text = tr["name"]

    aud_sec = ET.SubElement(media, "audio")
    a_sc = ET.SubElement(ET.SubElement(aud_sec, "format"), "samplecharacteristics")
    ET.SubElement(a_sc, "depth").text = "16" if is_ppro else "24"
    ET.SubElement(a_sc, "samplerate").text = "48000"

    a_xml_idx = 0
    for tr in audio_tracks:
        is_muted = tr["muted"]
        t_en = "FALSE" if is_muted else "TRUE"
        c_en = not is_muted
        if not is_ppro:
            a_xml_idx += 1
            tr_el = ET.SubElement(aud_sec, "track")
            for c_i, c in enumerate(tr["clips"], start=1):
                add_clipitem(tr_el, c, "audio", c_en, a_xml_idx, c_i)
            ET.SubElement(tr_el, "enabled").text = t_en
            ET.SubElement(tr_el, "locked").text = "FALSE"
            ET.SubElement(tr_el, "MZ.TrackName").text = tr["name"]
        else:
            st_clips = [c for c in tr["clips"] if int(c["meta"]["channels"]) >= 2]
            mo_clips = [c for c in tr["clips"] if int(c["meta"]["channels"]) < 2]
            if st_clips:
                for exp_i, ch_i in ((0, 1), (1, 2)):
                    a_xml_idx += 1
                    tr_el = ET.SubElement(aud_sec, "track", currentExplodedTrackIndex=str(exp_i), totalExplodedTrackCount="2", premiereTrackType="Stereo")
                    for c_i, c in enumerate(st_clips, start=1):
                        add_clipitem(tr_el, c, "audio", c_en, a_xml_idx, c_i, "stereo", ch_i)
                    ET.SubElement(tr_el, "enabled").text = t_en
                    ET.SubElement(tr_el, "locked").text = "FALSE"
                    ET.SubElement(tr_el, "outputchannelindex").text = str(ch_i)
                    ET.SubElement(tr_el, "MZ.TrackName").text = tr["name"]
            if mo_clips:
                a_xml_idx += 1
                tr_el = ET.SubElement(aud_sec, "track", premiereTrackType="Standard")
                for c_i, c in enumerate(mo_clips, start=1):
                    add_clipitem(tr_el, c, "audio", c_en, a_xml_idx, c_i, "mono", 1)
                ET.SubElement(tr_el, "enabled").text = t_en
                ET.SubElement(tr_el, "locked").text = "FALSE"
                ET.SubElement(tr_el, "outputchannelindex").text = "1"
                ET.SubElement(tr_el, "MZ.TrackName").text = tr["name"]

    if is_ppro:
        for members in link_groups.values():
            if len(members) < 2:
                continue
            aud_cnt = sum(1 for m in members if m["mediatype"] == "audio")
            for m in members:
                for tgt in members:
                    lk = ET.SubElement(m["el"], "link")
                    ET.SubElement(lk, "linkclipref").text = tgt["id"]
                    ET.SubElement(lk, "mediatype").text = tgt["mediatype"]
                    ET.SubElement(lk, "trackindex").text = str(tgt["trackindex"])
                    ET.SubElement(lk, "clipindex").text = str(tgt["clipindex"])
                    if tgt["mediatype"] == "audio" and aud_cnt >= 2:
                        ET.SubElement(lk, "groupindex").text = "1"

    pretty = minidom.parseString(ET.tostring(root, encoding="utf-8")).toprettyxml(indent="  ", encoding="UTF-8").decode("utf-8")
    lines = pretty.splitlines()
    lines.insert(1, "<!DOCTYPE xmeml>")
    output_xml.write_text("\n".join(lines), encoding="utf-8")


# ==============================================================================
# 6. HÀM CHẠY PHÂN TÍCH TRỰC TIẾP TRÊN THƯ MỤC QUAY THẬT
# ==============================================================================
def analyze_and_sync_project(project_dir: Path, z_threshold: float = 7.5):
    print(f"\n[1/4] Đang quét cấu trúc file tại: {project_dir}")
    print(f"      FFmpeg: {FFMPEG_BIN}")
    tracks_map = auto_discover_tracks(project_dir)
    if not tracks_map:
        raise RuntimeError("Không tìm thấy file Video/Audio nào trong thư mục này!")

    all_entries = [(t_name, fp) for t_name, flist in tracks_map.items() for fp in flist]
    print(f"      Phát hiện {len(tracks_map)} nhóm thiết bị với tổng cộng {len(all_entries)} file.")

    print(f"\n[2/4] Đang giải mã đa luồng & trích xuất Vân tay phổ 3 băng tần STFT (500Hz)...")
    clips = [None] * len(all_entries)

    def _decode_worker(idx_entry):
        idx, (t_name, fp) = idx_entry
        meta = probe_media(fp)
        spec_fp, rms = extract_multiband_fingerprint(fp, meta["has_audio"])
        return idx, {"track": t_name, "path": fp, "meta": meta, "fp": spec_fp, "rms": rms}

    workers = min(8, os.cpu_count() or 4)
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(_decode_worker, (i, item)) for i, item in enumerate(all_entries)]
        done = 0
        for fut in as_completed(futs):
            idx, c_data = fut.result()
            clips[idx] = c_data
            done += 1
            print(f"      -> [{done}/{len(all_entries)}] {c_data['track']}/{c_data['path'].name} ({c_data['meta']['duration']:.1f}s)")

    print(f"\n[3/4] Đang chạy Đồ thị tương quan chéo PluralEyes Graph Sync & RANSAC Clock Drift...")
    solve_pluraleyes_graph_sync(clips, z_threshold=z_threshold)

    first_vid = next((c["meta"] for c in clips if c["meta"]["has_video"]), None)
    fps_key = detect_best_fps_key(first_vid["fps"] if first_vid else 59.94)
    _, _, exact_fps = FPS_PRESETS[fps_key]
    seq_w = first_vid["width"] if first_vid else 3840
    seq_h = first_vid["height"] if first_vid else 2160

    cache_dir = project_dir / "_DriftFixed_Audio"
    uid_counter = 0

    def next_uid():
        nonlocal uid_counter
        uid_counter += 1
        return uid_counter

    track_clips_synced = {t: [] for t in tracks_map}
    track_clips_unsynced = {t: [] for t in tracks_map}
    report_rows = []
    max_synced_f = 0

    for c in clips:
        t_name = c["track"]
        meta = c["meta"]
        if c.get("synced"):
            slope = c.get("drift_slope", 0.0)
            ppm = slope * 1e6
            drift_f = slope * meta["duration"] * exact_fps
            st_f = max(0, int(round(c["timeline_sec"] * exact_fps)))

            if abs(drift_f) >= 1.0 and not meta["has_video"]:
                out_wav = cache_dir / f"{c['path'].stem}_drift_{ppm:+.1f}ppm.wav"
                if out_wav.is_file() or resample_audio_drift_wav(c["path"], out_wav, meta, slope):
                    meta = probe_media(out_wav)
                    slope = 0.0

            seq_dur_f = max(1, int(round(meta["duration"] * exact_fps)))
            if abs(drift_f) >= 1.0 and meta["has_video"]:
                segs = build_microcut_segments(meta, c["rms"], st_f, seq_dur_f, slope, exact_fps, next_uid)
            else:
                segs = [{"seg_uid": next_uid(), "meta": meta, "start_frame": st_f, "end_frame": st_f + seq_dur_f, "in_sec": 0.0, "out_sec": meta["duration"]}]

            for sg in segs:
                max_synced_f = max(max_synced_f, sg["end_frame"])
                track_clips_synced[t_name].append(sg)

            tag = "GỐC NEO" if c.get("is_anchor") else f"Z={c.get('z_score', 0.0):.1f}"
            print(f"   [KHỚP] {t_name}/{c['path'].name:<24} -> {c['timeline_sec']:8.3f}s (Frame {st_f:<7d}) | {tag} | Drift: {ppm:+.1f} ppm")
            report_rows.append({
                "track": t_name, "file": c["path"].name, "synced": True,
                "timeline_sec": round(c["timeline_sec"], 4), "start_frame": st_f,
                "z_score": round(float(c.get("z_score", 0.0)), 2), "drift_ppm": round(ppm, 2)
            })
        else:
            track_clips_unsynced[t_name].append(c)
            print(f"   [B-ROLL/CHƯA KHỚP] {t_name}/{c['path'].name} -> Đưa về cuối Track {t_name}")
            report_rows.append({"track": t_name, "file": c["path"].name, "synced": False})

    # Phân loại vai trò thiết bị & Gộp gọn 1 Máy = Đúng 1 Track duy nhất
    track_roles = {}
    has_ext_audio = False
    for t_name, flist in tracks_map.items():
        has_vid = any(f.suffix.lower() in VIDEO_EXTS for f in flist)
        if not has_vid:
            has_ext_audio = True
        track_roles[t_name] = (has_vid, *classify_track_role(t_name, has_vid))

    # Nếu không có máy ghi âm rời, tự giữ bật tiếng cho máy quay đầu tiên
    if not has_ext_audio:
        first_cam = min(tracks_map.keys(), key=lambda k: track_roles[k][3])
        hv, rl, _, pr = track_roles[first_cam]
        track_roles[first_cam] = (hv, rl, "clean", pr)

    merged_by_track = {}
    tail_cursor = max_synced_f + int(round(8.0 * exact_fps))
    for t_name in tracks_map:
        lane = merge_single_track_no_overlap(track_clips_synced[t_name], exact_fps)
        for u in track_clips_unsynced[t_name]:
            dur_f = max(1, int(round(u["meta"]["duration"] * exact_fps)))
            st_u = max(tail_cursor, (lane[-1]["end_frame"] + int(round(exact_fps))) if lane else tail_cursor)
            lane.append({"seg_uid": next_uid(), "meta": u["meta"], "start_frame": st_u, "end_frame": st_u + dur_f, "in_sec": 0.0, "out_sec": u["meta"]["duration"]})
            tail_cursor = st_u + dur_f + int(round(exact_fps))
        merged_by_track[t_name] = lane

    v_names = sorted([t for t in tracks_map if track_roles[t][0]], key=lambda t: (track_roles[t][3], t.lower()))
    a_names = sorted(
        [t for t in tracks_map if track_roles[t][2] != "strip"],
        key=lambda t: (track_roles[t][3] if not track_roles[t][0] else (40 if track_roles[t][2] == "clean" else 85), t.lower())
    )

    v_xml = [{"name": t, "clips": [x for x in merged_by_track[t] if x["meta"]["has_video"]]} for t in v_names if merged_by_track[t]]
    a_xml = [{"name": t, "muted": (track_roles[t][2] == "mute"), "clips": [x for x in merged_by_track[t] if x["meta"]["has_audio"]]} for t in a_names if merged_by_track[t]]

    total_f = max([ max_synced_f ] + [ c["end_frame"] for tr in (v_xml + a_xml) for c in tr["clips"] ])

    print(f"\n[4/4] Đang xuất Timeline XML ({len(v_xml)} Video Track, {len(a_xml)} Audio Track)...")
    out_res = project_dir / f"Synced_{project_dir.name}_Resolve.xml"
    out_ppro = project_dir / f"Synced_{project_dir.name}_Premiere.xml"
    out_json = project_dir / "Sync_Analysis_Report.json"

    export_fcp7_xml(out_res, f"Synced_{project_dir.name}", fps_key, seq_w, seq_h, v_xml, a_xml, total_f, "resolve")
    export_fcp7_xml(out_ppro, f"Synced_{project_dir.name}", fps_key, seq_w, seq_h, v_xml, a_xml, total_f, "premiere")
    out_json.write_text(json.dumps(report_rows, ensure_ascii=False, indent=2), encoding="utf-8")

    print(f"\nHOÀN TẤT 100%!")
    print(f"  - DaVinci Resolve XML : {out_res}")
    print(f"  - Premiere Pro XML    : {out_ppro}")
    print(f"  - Báo cáo thông số DSP: {out_json}")


if __name__ == "__main__":
    target_folder = sys.argv[1] if len(sys.argv) > 1 else ""
    if not target_folder:
        import tkinter as tk
        from tkinter import filedialog
        root = tk.Tk()
        root.withdraw()
        root.attributes("-topmost", True)
        target_folder = filedialog.askdirectory(title="Chọn thư mục chứa Video & Audio cần phân tích Sync")
        root.destroy()

    if target_folder and Path(target_folder).is_dir():
        analyze_and_sync_project(Path(target_folder))
    else:
        print("Đã hủy hoặc thư mục không hợp lệ.")

#!/usr/bin/env python3
"""goodnotes2papyrus.py — GoodNotes 6 (.goodnotes) を Papyrus (.papyrus) に変換するツール。

Usage:
    python3 goodnotes2papyrus.py INPUT.goodnotes [-o OUT.papyrus]
            [--title NAME] [--uuid-filename] [--uncompressed]
            [--debug-json PATH] [--report PATH]
    python3 goodnotes2papyrus.py --verify OUT.papyrus --source INPUT.goodnotes
"""

from __future__ import annotations

import argparse
import base64
import hashlib
import io
import json
import math
import os
import shutil
import struct
import subprocess
import sys
import uuid
import zipfile
import zlib
from collections import Counter
from pathlib import Path
from typing import Any

import goodnotes2pdf as gn

try:
    from PIL import Image, ImageOps
    HAS_PILLOW = True
except ImportError:
    HAS_PILLOW = False


# --------------------------------------------------------------------------
# 定数
# --------------------------------------------------------------------------

NS = uuid.uuid5(uuid.NAMESPACE_URL, "https://github.com/fkunn1326/Papyrus/goodnotes-import")
GN_TO_PT = 6.0 / 11.0
PT_TO_GN = 11.0 / 6.0
PAGE_GAP = 40.0
DEFAULT_PAGE_DIMS = (455.04, 588.45)

ENVELOPE_MAGIC = b"PAPYRUS"
ENVELOPE_VERSION = 1
ENVELOPE_HEADER_LEN = 16
MIN_COMPRESS_SIZE = 256
MAX_UNCOMPRESSED_BYTES = 512 * 1024 * 1024
UINT64_MAX = (1 << 64) - 1
MAX_IMAGE_DIM = 2048

PALETTE: dict[str, tuple[float, float, float]] = {
    "black": (0.0, 0.0, 0.0),
    "blue": (0.08, 0.30, 0.95),
    "red": (0.90, 0.08, 0.10),
    "yellow": (1.0, 0.88, 0.0),
    "green": (0.20, 0.85, 0.30),
    "pink": (1.0, 0.25, 0.55),
    "cyan": (0.0, 0.75, 1.0),
}

VALID_LINE_STYLES = {"solid", "dotted", "dashed"}
VALID_BACKGROUNDS = {"blank", "ruled", "dotted", "looseLeaf"}
VALID_SHAPE_KINDS = {"直線", "円", "楕円", "長方形", "三角形", "放物線"}

SHARED_PAGE_CONFIG: dict[str, Any] = {
    "size": "a4",
    "orientation": "portrait",
    "background": "blank",
    "showsSpreads": False,
    "scrollDirection": "topToBottom",
}


# --------------------------------------------------------------------------
# 決定的 UUID (§6.11)
# --------------------------------------------------------------------------

def make_note_id(source_stem: str) -> str:
    return str(uuid.uuid5(NS, "note:" + source_stem)).upper()


def make_page_id(goodnotes_page_uuid: str) -> str:
    return str(uuid.uuid5(NS, "page:" + goodnotes_page_uuid.lower())).upper()


def make_image_id(att_uuid: str) -> str:
    return str(uuid.uuid5(NS, "image:" + att_uuid)).upper()


def make_pdf_id(sha256_hex: str) -> str:
    return str(uuid.uuid5(NS, "pdf:" + sha256_hex)).upper()


def make_outline_id(item_uuid: str) -> str:
    return str(uuid.uuid5(NS, "outline:" + item_uuid)).upper()


# --------------------------------------------------------------------------
# エンベロープ (§4.1 / §6.12)
# --------------------------------------------------------------------------

def encode_envelope(archive: dict[str, Any], uncompressed: bool = False) -> tuple[bytes, bool]:
    """アーカイブ辞書を .papyrus バイト列にエンコードする。(data, is_compressed) を返す。"""
    raw = json.dumps(
        archive, ensure_ascii=False, separators=(",", ":"), allow_nan=False
    ).encode("utf-8")
    if uncompressed or len(raw) < MIN_COMPRESS_SIZE or len(raw) > MAX_UNCOMPRESSED_BYTES:
        return raw, False
    comp = zlib.compress(raw, 1)
    if len(comp) + ENVELOPE_HEADER_LEN < len(raw):
        header = ENVELOPE_MAGIC + bytes([ENVELOPE_VERSION]) + struct.pack("<Q", len(raw))
        return header + comp, True
    return raw, False


def decode_envelope(data: bytes) -> tuple[dict[str, Any], bool]:
    """.papyrus バイト列を読み込み、(archive_dict, was_compressed) を返す。"""
    if data.startswith(ENVELOPE_MAGIC):
        if len(data) < ENVELOPE_HEADER_LEN:
            raise ValueError("Truncated PAPYRUS header (< 16 bytes)")
        ver = data[7]
        if ver != ENVELOPE_VERSION:
            raise ValueError(f"Unsupported PAPYRUS envelope version: {ver}")
        expected_len = struct.unpack("<Q", data[8:16])[0]
        if expected_len > MAX_UNCOMPRESSED_BYTES:
            raise ValueError(f"Uncompressed length exceeds limit: {expected_len}")
        dobj = zlib.decompressobj()
        raw = dobj.decompress(data[16:], MAX_UNCOMPRESSED_BYTES + 1)
        raw += dobj.flush()
        if not dobj.eof or dobj.unused_data:
            raise ValueError("Corrupted zlib stream or trailing bytes")
        if len(raw) != expected_len:
            raise ValueError(
                f"Uncompressed length mismatch: header={expected_len}, actual={len(raw)}"
            )
        return json.loads(raw.decode("utf-8")), True
    return json.loads(data.decode("utf-8")), False


# --------------------------------------------------------------------------
# 座標・ベジェ・色・線種ユーティリティ (§6.2, §6.3)
# --------------------------------------------------------------------------

def page_origins(dims: list[tuple[float, float]]) -> list[tuple[float, float]]:
    """縦送り・混合サイズ中央寄せのページ原点リストを返す (pt)。"""
    if not dims:
        return []
    max_w = max(w for w, _ in dims)
    y = 0.0
    out: list[tuple[float, float]] = []
    for w, h in dims:
        out.append(((max_w - w) / 2.0, y))
        y += h + PAGE_GAP
    return out


def xf(page_index: int, p: tuple[float, float], origins: list[tuple[float, float]]) -> tuple[float, float]:
    """GoodNotes ページローカル座標 -> Papyrus 文書座標 (pt)。"""
    ox, oy = origins[page_index]
    return (ox + p[0] * GN_TO_PT, oy + p[1] * GN_TO_PT)


def inv_xf(page_index: int, p: tuple[float, float], origins: list[tuple[float, float]]) -> tuple[float, float]:
    """Papyrus 文書座標 (pt) -> GoodNotes ページローカル座標。"""
    ox, oy = origins[page_index]
    return ((p[0] - ox) * PT_TO_GN, (p[1] - oy) * PT_TO_GN)


def quad_to_cubic(
    p0: tuple[float, float], c: tuple[float, float], p1: tuple[float, float]
) -> tuple[tuple[float, float], tuple[float, float], tuple[float, float], tuple[float, float]]:
    """2 次ベジェ (p0, c, p1) を等価な 3 次ベジェ (p0, c1, c2, p1) に昇次する。"""
    c1 = (p0[0] + (2.0 / 3.0) * (c[0] - p0[0]), p0[1] + (2.0 / 3.0) * (c[1] - p0[1]))
    c2 = (p1[0] + (2.0 / 3.0) * (c[0] - p1[0]), p1[1] + (2.0 / 3.0) * (c[1] - p1[1]))
    return (p0, c1, c2, p1)


def line_to_cubic(
    p0: tuple[float, float], p1: tuple[float, float]
) -> tuple[tuple[float, float], tuple[float, float], tuple[float, float], tuple[float, float]]:
    """線分 (p0, p1) を 3 次ベジェ（制御点を 1/3, 2/3 に配置）にする。"""
    dx = (p1[0] - p0[0]) / 3.0
    dy = (p1[1] - p0[1]) / 3.0
    return (p0, (p0[0] + dx, p0[1] + dy), (p1[0] - dx, p1[1] - dy), p1)


def make_curve_block(
    cubics: list[tuple[tuple[float, float], tuple[float, float], tuple[float, float], tuple[float, float]]]
) -> dict[str, Any]:
    """3 次ベジェ列を localOrigin 相対の StrokeGeometry.curves 辞書にする。"""
    if not cubics:
        return {"curves": {"_0": {"localOrigin": {"x": 0.0, "y": 0.0}, "curves": []}}}
    xs = [pt[0] for c in cubics for pt in c]
    ys = [pt[1] for c in cubics for pt in c]
    ox = min(xs)
    oy = min(ys)
    rel_curves = []
    for p0, p1, p2, p3 in cubics:
        rel_curves.append({
            "p0": {"x": p0[0] - ox, "y": p0[1] - oy},
            "p1": {"x": p1[0] - ox, "y": p1[1] - oy},
            "p2": {"x": p2[0] - ox, "y": p2[1] - oy},
            "p3": {"x": p3[0] - ox, "y": p3[1] - oy},
        })
    return {
        "curves": {
            "_0": {
                "localOrigin": {"x": ox, "y": oy},
                "curves": rel_curves,
            }
        }
    }


def make_dot_geometry(center: tuple[float, float], radius: float) -> dict[str, Any]:
    return {"dot": {"center": {"x": center[0], "y": center[1]}, "radius": max(0.001, radius)}}


def color_style(rgba: list[float] | tuple[float, ...]) -> tuple[tuple[float, float, float], float]:
    """GoodNotes の RGBA リストから (rgb, clamped_opacity) を返す。"""
    if len(rgba) >= 3:
        rgb = (
            max(0.0, min(1.0, float(rgba[0]))) if math.isfinite(rgba[0]) else 0.0,
            max(0.0, min(1.0, float(rgba[1]))) if math.isfinite(rgba[1]) else 0.0,
            max(0.0, min(1.0, float(rgba[2]))) if math.isfinite(rgba[2]) else 0.0,
        )
    else:
        rgb = (0.0, 0.0, 0.0)
    alpha = float(rgba[3]) if len(rgba) >= 4 and math.isfinite(rgba[3]) else (
        float(rgba[0]) if len(rgba) == 1 and math.isfinite(rgba[0]) else 1.0
    )
    return rgb, max(0.05, min(1.0, alpha))


def srgb_to_linear(c: float) -> float:
    """sRGB (0..1) をリニア RGB (0..1) に変換する (IEC 61966-2-1)。"""
    c = max(0.0, min(1.0, c))
    if c <= 0.04045:
        return c / 12.92
    return ((c + 0.055) / 1.055) ** 2.4


def rgb_srgb_to_linear(rgb: tuple[float, float, float]) -> tuple[float, float, float]:
    return (srgb_to_linear(rgb[0]), srgb_to_linear(rgb[1]), srgb_to_linear(rgb[2]))


def format_ink_color(rgb: tuple[float, float, float], linearize: bool = False) -> str:
    """RGB を Papyrus の InkColor 文字列（パレット名または rgb:r,g,b）にする。"""
    if linearize:
        rgb = rgb_srgb_to_linear(rgb)
    r, g, b = rgb
    for name, (pr, pg, pb) in PALETTE.items():
        if abs(r - pr) <= 1e-6 and abs(g - pg) <= 1e-6 and abs(b - pb) <= 1e-6:
            return name
    return f"rgb:{r:.6g},{g:.6g},{b:.6g}"


def classify_line_style(dash: list[float] | None) -> str:
    if not dash:
        return "solid"
    if dash[0] <= 1e-6:
        return "dotted"
    return "dashed"


def _pts_valid(pts: list[tuple[float, float]]) -> bool:
    return all(
        math.isfinite(x) and math.isfinite(y) and -2000.0 <= x <= 20000.0 and -2000.0 <= y <= 20000.0
        for x, y in pts
    )


# --------------------------------------------------------------------------
# 図形デコード・分類・ジオメトリ生成 (§6.6)
# --------------------------------------------------------------------------

def _extract_shape_width(s: dict[int, tuple[str, Any]]) -> float:
    """field 9.15 から線幅(pt)を読む。wire type 'f' と 'b' の両方を扱う。"""
    if 15 not in s:
        return 1.0
    wt, v = s[15]
    w = 0.0
    if wt == "f" and len(v) == 4:
        w = struct.unpack("<f", v)[0]
    elif wt == "b":
        f = gn.pb_floats(v)
        if f:
            w = f[0]
    if not math.isfinite(w) or w <= 0.0:
        return 1.0
    return float(w)


def decode_polygon_shape(elem: dict[int, bytes]) -> dict[str, Any] | None:
    """field 9.1 の多角形/直線を読む。"""
    if 9 not in elem:
        return None
    try:
        s = {fn: (wt, v) for fn, wt, v in gn.pb_fields(elem[9])}
        if 1 not in s or s[1][0] != "b":
            return None
        pts: list[tuple[float, float]] = []
        for fn, wt, v in gn.pb_fields(s[1][1]):
            if fn == 1 and wt == "b":
                f = gn.pb_floats(v)
                if len(f) >= 2:
                    pts.append((float(f[0]), float(f[1])))
        if not pts or not _pts_valid(pts):
            return None
        width = _extract_shape_width(s)
        return {"width": width, "pts": pts}
    except Exception:
        return None


def decode_curve_shape(elem: dict[int, bytes]) -> dict[str, Any] | None:
    """field 9.2 の 2 次ベジェ（3 点）を読む。"""
    if 9 not in elem:
        return None
    try:
        s = {fn: (wt, v) for fn, wt, v in gn.pb_fields(elem[9])}
        if 2 not in s or s[2][0] != "b":
            return None
        q = {fn: (wt, v) for fn, wt, v in gn.pb_fields(s[2][1])}
        pts: list[tuple[float, float]] = []
        for k in (1, 2, 3):
            if k in q and q[k][0] == "b":
                f = gn.pb_floats(q[k][1])
                if len(f) >= 2:
                    pts.append((float(f[0]), float(f[1])))
        if len(pts) != 3 or not _pts_valid(pts):
            return None
        width = _extract_shape_width(s)
        return {"width": width, "pts": pts}
    except Exception:
        return None


def decode_ellipse_shape(elem: dict[int, bytes]) -> dict[str, Any] | None:
    """field 9.4 の楕円（中心・半径・回転角）を読む。"""
    if 9 not in elem:
        return None
    try:
        s = {fn: (wt, v) for fn, wt, v in gn.pb_fields(elem[9])}
        if 4 not in s or s[4][0] != "b":
            return None
        q = {fn: (wt, v) for fn, wt, v in gn.pb_fields(s[4][1])}
        c = gn.pb_floats(q[1][1]) if 1 in q and q[1][0] == "b" else []
        r = gn.pb_floats(q[2][1]) if 2 in q and q[2][0] == "b" else []
        if len(c) < 2 or len(r) < 2:
            return None
        cx, cy = float(c[0]), float(c[1])
        rx, ry = abs(float(r[0])), abs(float(r[1]))
        if not (_pts_valid([(cx, cy)]) and math.isfinite(rx) and math.isfinite(ry) and rx > 0 and ry > 0):
            return None
        rot = 0.0
        if 3 in q and q[3][0] == "f" and len(q[3][1]) == 4:
            rot_val = struct.unpack("<f", q[3][1])[0]
            if math.isfinite(rot_val):
                rot = float(rot_val)
        width = _extract_shape_width(s)
        return {"width": width, "center": (cx, cy), "rx": rx, "ry": ry, "rotation": rot}
    except Exception:
        return None


def shape_world_point(
    pt: tuple[float, float], center: tuple[float, float], rotation: float
) -> tuple[float, float]:
    c = math.cos(rotation)
    s = math.sin(rotation)
    return (center[0] + c * pt[0] - s * pt[1], center[1] + s * pt[0] + c * pt[1])


def shape_to_geometry(shape: dict[str, Any]) -> dict[str, Any]:
    """Papyrus の InkShape.geometry（Shapes.swift）と同一の 3 次ベジェ列を生成する。"""
    kind = shape["kind"]
    center = (shape["center"]["x"], shape["center"]["y"])
    rot = shape["rotation"]

    if kind in ("円", "楕円"):
        if "circleRadius" in shape["extent"]:
            r = shape["extent"]["circleRadius"]["_0"]
            hw, hh = r, r
        else:
            sz = shape["extent"]["axes"]["_0"]
            hw, hh = sz["width"] / 2.0, sz["height"] / 2.0
        n = 32
        step = 2.0 * math.pi / n
        k = (4.0 / 3.0) * math.tan(step / 4.0)
        cubics = []
        for i in range(n):
            a = i * step
            b = a + step
            p = (math.cos(a) * hw, math.sin(a) * hh)
            q = (math.cos(b) * hw, math.sin(b) * hh)
            u = (-math.sin(a) * hw, math.cos(a) * hh)
            v = (-math.sin(b) * hw, math.cos(b) * hh)
            p0 = shape_world_point(p, center, rot)
            p1 = shape_world_point((p[0] + u[0] * k, p[1] + u[1] * k), center, rot)
            p2 = shape_world_point((q[0] - v[0] * k, q[1] - v[1] * k), center, rot)
            p3 = shape_world_point(q, center, rot)
            cubics.append((p0, p1, p2, p3))
        return make_curve_block(cubics)

    if kind == "長方形":
        sz = shape["extent"]["axes"]["_0"]
        hw, hh = sz["width"] / 2.0, sz["height"] / 2.0
        local_pts = [(-hw, -hh), (hw, -hh), (hw, hh), (-hw, hh)]
    else:
        local_pts = [(v["x"], v["y"]) for v in shape["vertices"]]

    world_pts = [shape_world_point(p, center, rot) for p in local_pts]
    if kind != "直線" and world_pts:
        world_pts.append(world_pts[0])
    cubics = [line_to_cubic(world_pts[i], world_pts[i + 1]) for i in range(len(world_pts) - 1)]
    return make_curve_block(cubics)


def classify_polygon(
    pts_gn: list[tuple[float, float]],
    page_index: int,
    origins: list[tuple[float, float]],
    width_pt: float,
) -> tuple[dict[str, Any] | None, dict[str, Any]]:
    """GoodNotes 多角形頂点列を分類し、(shape_or_None, inkGeometry) を返す。"""
    pts = list(pts_gn)
    # 末尾が始点と重複していれば 1 点落とす (§6.6)
    closed = len(pts) > 2
    if len(pts) >= 2 and math.hypot(pts[-1][0] - pts[0][0], pts[-1][1] - pts[0][1]) <= 1e-4:
        pts = pts[:-1]
        closed = True

    if len(pts) == 1:
        # 縮退（同一点）はドットにする
        c = xf(page_index, pts[0], origins)
        return None, make_dot_geometry(c, width_pt / 2.0)

    wpts = [xf(page_index, p, origins) for p in pts]

    if len(wpts) == 2:
        p0, p1 = wpts
        if math.hypot(p1[0] - p0[0], p1[1] - p0[1]) <= 1e-8:
            return None, make_dot_geometry(p0, width_pt / 2.0)
        cx = (p0[0] + p1[0]) / 2.0
        cy = (p0[1] + p1[1]) / 2.0
        shape = {
            "kind": "直線",
            "center": {"x": cx, "y": cy},
            "rotation": 0.0,
            "extent": {"axes": {"_0": {"width": 0.0, "height": 0.0}}},
            "vertices": [
                {"x": p0[0] - cx, "y": p0[1] - cy},
                {"x": p1[0] - cx, "y": p1[1] - cy},
            ],
        }
        return shape, shape_to_geometry(shape)

    if len(wpts) == 3 and closed:
        p0, p1, p2 = wpts
        cross = (p1[0] - p0[0]) * (p2[1] - p0[1]) - (p1[1] - p0[1]) * (p2[0] - p0[0])
        if abs(cross) > 1e-6:
            cx = (p0[0] + p1[0] + p2[0]) / 3.0
            cy = (p0[1] + p1[1] + p2[1]) / 3.0
            xs = [p[0] for p in wpts]
            ys = [p[1] for p in wpts]
            shape = {
                "kind": "三角形",
                "center": {"x": cx, "y": cy},
                "rotation": 0.0,
                "extent": {"axes": {"_0": {"width": max(xs) - min(xs), "height": max(ys) - min(ys)}}},
                "vertices": [
                    {"x": p[0] - cx, "y": p[1] - cy} for p in wpts
                ],
            }
            return shape, shape_to_geometry(shape)

    if len(wpts) == 4 and closed:
        rect_shape = _try_classify_rectangle(wpts)
        if rect_shape is not None:
            return rect_shape, shape_to_geometry(rect_shape)

    # 5 点以上 or 分類不能 → 曲線のみ（shape なし）
    ring = wpts + [wpts[0]] if closed else wpts
    cubics = [line_to_cubic(ring[i], ring[i + 1]) for i in range(len(ring) - 1)]
    return None, make_curve_block(cubics)


def _try_classify_rectangle(wpts: list[tuple[float, float]]) -> dict[str, Any] | None:
    """4 点が長方形（対辺等長・隣辺直交）なら長方形 InkShape を返す。"""
    edges = [
        (wpts[(i + 1) % 4][0] - wpts[i][0], wpts[(i + 1) % 4][1] - wpts[i][1])
        for i in range(4)
    ]
    lens = [math.hypot(dx, dy) for dx, dy in edges]
    if any(L <= 1e-6 for L in lens):
        return None
    # 対辺が等長か (相対誤差 2% 以内)
    if abs(lens[0] - lens[2]) > max(lens[0], lens[2]) * 0.02:
        return None
    if abs(lens[1] - lens[3]) > max(lens[1], lens[3]) * 0.02:
        return None
    # 隣辺が直交か (cos θ < 0.03 ≒ 1.7 度以内)
    for i in range(4):
        e1 = edges[i]
        e2 = edges[(i + 1) % 4]
        cos_a = abs(e1[0] * e2[0] + e1[1] * e2[1]) / (lens[i] * lens[(i + 1) % 4])
        if cos_a > 0.03:
            return None

    # 向きを y 下向きの時計回り (p1-p0) × (p2-p1) > 0 に揃える
    pts = list(wpts)
    cross = edges[0][0] * edges[1][1] - edges[0][1] * edges[1][0]
    if cross < 0:
        pts = [pts[0], pts[3], pts[2], pts[1]]

    e0 = (pts[1][0] - pts[0][0], pts[1][1] - pts[0][1])
    e1 = (pts[2][0] - pts[1][0], pts[2][1] - pts[1][1])
    w = (math.hypot(*e0) + math.hypot(pts[3][0] - pts[2][0], pts[3][1] - pts[2][1])) / 2.0
    h = (math.hypot(*e1) + math.hypot(pts[0][0] - pts[3][0], pts[0][1] - pts[3][1])) / 2.0
    cx = sum(p[0] for p in pts) / 4.0
    cy = sum(p[1] for p in pts) / 4.0
    rot = math.atan2(e0[1], e0[0])
    # -π/2〜π/2 付近に正規化せずそのまま保持（-π〜π）
    if abs(rot) < 1e-9:
        rot = 0.0
    return {
        "kind": "長方形",
        "center": {"x": cx, "y": cy},
        "rotation": rot,
        "extent": {"axes": {"_0": {"width": w, "height": h}}},
        "vertices": [],
    }


def build_ellipse_shape(
    center_gn: tuple[float, float],
    rx_gn: float,
    ry_gn: float,
    rotation: float,
    page_index: int,
    origins: list[tuple[float, float]],
) -> tuple[dict[str, Any], dict[str, Any]]:
    """楕円/円の InkShape と 32 分割ジオメトリを返す。"""
    cx, cy = xf(page_index, center_gn, origins)
    rx = rx_gn * GN_TO_PT
    ry = ry_gn * GN_TO_PT
    if abs(rx - ry) <= max(rx, ry) * 1e-3:
        r = (rx + ry) / 2.0
        shape: dict[str, Any] = {
            "kind": "円",
            "center": {"x": cx, "y": cy},
            "rotation": rotation,
            "extent": {"circleRadius": {"_0": r}},
            "vertices": [],
        }
    else:
        shape = {
            "kind": "楕円",
            "center": {"x": cx, "y": cy},
            "rotation": rotation,
            "extent": {"axes": {"_0": {"width": 2.0 * rx, "height": 2.0 * ry}}},
            "vertices": [],
        }
    return shape, shape_to_geometry(shape)


# --------------------------------------------------------------------------
# 画像デコード・縮小・premultiply (§6.7)
# --------------------------------------------------------------------------

def premultiply_rgba(rgba_bytes: bytes) -> bytes:
    """Straight RGBA8 バイト列を Premultiplied RGBA8 に変換する。"""
    out = bytearray(rgba_bytes)
    for i in range(0, len(out), 4):
        a = out[i + 3]
        if a == 255:
            continue
        if a == 0:
            out[i] = 0
            out[i + 1] = 0
            out[i + 2] = 0
        else:
            out[i] = (out[i] * a + 127) // 255
            out[i + 1] = (out[i + 1] * a + 127) // 255
            out[i + 2] = (out[i + 2] * a + 127) // 255
    return bytes(out)


def decode_and_prepare_image(data: bytes) -> tuple[int, int, bytes]:
    """画像バイト列を EXIF 補正・長辺 2048 縮小・premultiplied RGBA に変換する。"""
    if HAS_PILLOW:
        with Image.open(io.BytesIO(data)) as im:
            im = ImageOps.exif_transpose(im).convert("RGBA")
            if max(im.width, im.height) > MAX_IMAGE_DIM:
                im.thumbnail((MAX_IMAGE_DIM, MAX_IMAGE_DIM), Image.LANCZOS)
            w, h = im.width, im.height
            raw = im.tobytes("raw", "RGBA")
        return w, h, premultiply_rgba(raw)

    magick = shutil.which("magick") or shutil.which("convert")
    if not magick:
        raise RuntimeError(
            "Pillow がインストールされておらず、ImageMagick (magick) も見つかりません。"
        )
    # まず EXIF 補正・縮小後の寸法を取得
    dim_proc = subprocess.run(
        [magick, "-", "-auto-orient", "-resize", f"{MAX_IMAGE_DIM}x{MAX_IMAGE_DIM}>",
         "-format", "%w %h", "info:"],
        input=data,
        capture_output=True,
        check=True,
    )
    parts = dim_proc.stdout.decode("ascii").strip().split()
    w, h = int(parts[0]), int(parts[1])
    rgba_proc = subprocess.run(
        [magick, "-", "-auto-orient", "-resize", f"{MAX_IMAGE_DIM}x{MAX_IMAGE_DIM}>",
         "-alpha", "on", "-depth", "8", "rgba:-"],
        input=data,
        capture_output=True,
        check=True,
    )
    raw = rgba_proc.stdout
    if len(raw) != w * h * 4:
        raise RuntimeError(f"Unexpected RGBA byte length from magick: {len(raw)} != {w * h * 4}")
    return w, h, premultiply_rgba(raw)


# --------------------------------------------------------------------------
# GoodNotes 読み取り（自前走査 §5.2〜5.4）
# --------------------------------------------------------------------------

def _detect_pencil(blob: bytes) -> bool:
    """bv41 展開後のテンプレート文字列から鉛筆かどうかを推定する。"""
    raw = gn.unpack_bv41(blob)
    if not raw or raw[:4] != b"tpl\x00":
        return False
    end = raw.find(b"\x00", 8)
    if end < 0:
        return False
    tpl = raw[8:end]
    # 通常のボールペンは b'vuA(v)A(S(uu))A(S(uuuu))vA(f)' (len 29)。
    # 鉛筆はテクスチャ等が入る別テンプレート。
    return b"pencil" in tpl.lower() or (tpl != gn.TEMPLATE[:-1] and b"A(S(uuuu))" in tpl)


def read_goodnotes_schema(z: zipfile.ZipFile, names: set[str]) -> int | None:
    if "schema.pb" not in names:
        return None
    try:
        for fn, wt, v in gn.pb_fields(z.read("schema.pb")):
            if fn == 1 and wt == "v":
                return int(v)
    except Exception:
        pass
    return None


def scan_goodnotes(path: str | Path) -> dict[str, Any]:
    """GoodNotes ファイルを自前走査して中間モデルを返す（read_document は使わない）。"""
    warnings: list[str] = []
    with zipfile.ZipFile(path) as z:
        names = set(z.namelist())
        schema_ver = read_goodnotes_schema(z, names)
        if schema_ver is not None and schema_ver != 31:
            warnings.append(f"schema version {schema_ver} != 31 (best-effort)")

        order: list[tuple[str, str]] = []
        if "index.notes.pb" in names:
            for rec in gn.pb_stream(z.read("index.notes.pb")):
                f = gn.pb_fields(rec)
                if len(f) >= 2 and f[0][1] == "b" and f[1][1] == "b":
                    order.append((gn.pb_str(f[0][2]), gn.pb_str(f[1][2])))
        if not order:
            order = [
                (n[len("notes/"):], n)
                for n in sorted(names)
                if n.startswith("notes/")
            ]

        try:
            bg_map = gn.read_page_backgrounds(z, names)
        except Exception as e:
            bg_map = {}
            warnings.append(f"failed to read page backgrounds: {e}")

        outline_roots = gn.read_outline(z, names)

        pages: list[dict[str, Any]] = []
        for puid, key in order:
            bg_bytes = bg_map.get(puid[:-1]) or bg_map.get(puid)
            page: dict[str, Any] = {
                "uuid": puid,
                "key": key,
                "background": bg_bytes,
                "elements": [],
                "texts": 0,
                "hidden": 0,
                "unknown": 0,
                "rotated_images": 0,
            }
            if key in names:
                for rec in gn.pb_stream(z.read(key)):
                    fs = gn.pb_fields(rec)
                    if not fs:
                        continue
                    nums = [fn for fn, wt, v in fs]
                    if nums[0] == 7:
                        elem = {fn: v for fn, wt, v in gn.pb_fields(fs[0][2])}
                        if 2 not in elem:
                            continue
                        if 14 in elem:
                            page["hidden"] += 1
                            continue
                        rgba = gn.pb_floats(elem[4]) if 4 in elem else []
                        rgb, opacity = color_style(rgba)
                        parsed = _parse_element_7(elem, rgb, opacity)
                        if parsed is None:
                            page["unknown"] += 1
                        else:
                            page["elements"].append(parsed)
                    elif nums == [1]:
                        img_el = _parse_image_element(fs[0][2], z, names)
                        if img_el is None:
                            page["unknown"] += 1
                        else:
                            if img_el.get("rotated_warning"):
                                page["rotated_images"] += 1
                            page["elements"].append(img_el)
                    elif nums == [21]:
                        page["texts"] += 1
            pages.append(page)

    return {
        "schema": schema_ver,
        "pages": pages,
        "outline_roots": outline_roots,
        "warnings": warnings,
    }


def _parse_element_7(
    elem: dict[int, bytes], rgb: tuple[float, float, float], opacity: float
) -> dict[str, Any] | None:
    """要素 field 7 を §5.3 の優先順で分類して中間要素辞書を返す。"""
    # 1. pen / pencil (decode_drawing)
    # GoodNotes の線幅も座標と同じ GoodNotes 単位 (pt * 11/6) なので 6/11 倍して pt に変換する。
    d = gn.decode_drawing(elem[2])
    if d and len(d["pts"]) >= 2 and _pts_valid(d["pts"]):
        w = float(d["width"]) * GN_TO_PT
        if not math.isfinite(w) or w <= 0.0:
            w = 1.0
        is_hl = gn.is_highlighter(rgb)
        eff_opacity = 0.45 if (is_hl and opacity >= 0.99) else opacity
        is_pencil = (not is_hl) and _detect_pencil(elem[2])
        kind = "highlighter" if is_hl else ("pencil" if is_pencil else "pen")
        return {
            "kind": kind,
            "pts": d["pts"],
            "width_pt": w,
            "rgb": rgb,
            "opacity": eff_opacity,
            "dash": d.get("dash"),
            "is_highlighter": is_hl,
        }
    if d and len(d["pts"]) == 1 and _pts_valid(d["pts"]) and d["width"] > 0:
        is_hl = gn.is_highlighter(rgb)
        eff_opacity = 0.45 if (is_hl and opacity >= 0.99) else opacity
        return {
            "kind": "highlighter" if is_hl else "pen",
            "pts": d["pts"],
            "width_pt": float(d["width"]) * GN_TO_PT,
            "rgb": rgb,
            "opacity": eff_opacity,
            "dash": d.get("dash"),
            "is_highlighter": is_hl,
        }

    # 2. variable width pen (decode_variable)
    v = gn.decode_variable(elem[2])
    if v and len(v["pts"]) >= 2 and _pts_valid(v["pts"]):
        w = float(v["width"]) * GN_TO_PT
        if not math.isfinite(w) or w <= 0.0:
            w = 1.0
        is_hl = gn.is_highlighter(rgb)
        eff_opacity = 0.45 if (is_hl and opacity >= 0.99) else opacity
        return {
            "kind": "variable",
            "pts": v["pts"],
            "width_pt": w,
            "rgb": rgb,
            "opacity": eff_opacity,
            "dash": None,
            "is_highlighter": is_hl,
        }

    # 3. shape-polygon (field 9.1)
    poly = decode_polygon_shape(elem)
    if poly is not None:
        is_hl = gn.is_highlighter(rgb)
        return {
            "kind": "shape-polygon",
            "pts": poly["pts"],
            "width_pt": poly["width"] * GN_TO_PT,
            "rgb": rgb,
            "opacity": 0.45 if (is_hl and opacity >= 0.99) else opacity,
            "dash": None,
            "is_highlighter": is_hl,
        }

    # 4. curve (field 9.2)
    crv = decode_curve_shape(elem)
    if crv is not None:
        is_hl = gn.is_highlighter(rgb)
        return {
            "kind": "curve",
            "pts": crv["pts"],
            "width_pt": crv["width"] * GN_TO_PT,
            "rgb": rgb,
            "opacity": 0.45 if (is_hl and opacity >= 0.99) else opacity,
            "dash": None,
            "is_highlighter": is_hl,
        }

    # 5. shape-ellipse (field 9.4)
    ell = decode_ellipse_shape(elem)
    if ell is not None:
        is_hl = gn.is_highlighter(rgb)
        return {
            "kind": "shape-ellipse",
            "center": ell["center"],
            "rx": ell["rx"],
            "ry": ell["ry"],
            "rotation": ell["rotation"],
            "width_pt": ell["width"] * GN_TO_PT,
            "rgb": rgb,
            "opacity": 0.45 if (is_hl and opacity >= 0.99) else opacity,
            "dash": None,
            "is_highlighter": is_hl,
        }

    return None


def _parse_image_element(
    payload: bytes, z: zipfile.ZipFile, names: set[str]
) -> dict[str, Any] | None:
    """要素 [1]（画像）を解析する (§6.7)。"""
    try:
        sub = {fn: v for fn, wt, v in gn.pb_fields(payload)}
        if 2 not in sub or 4 not in sub:
            return None
        frame = {fn: v for fn, wt, v in gn.pb_fields(sub[2])}
        origin = gn.pb_floats(frame[1])
        size = gn.pb_floats(frame[2])
        if len(origin) < 2 or len(size) < 2:
            return None
        if not (_pts_valid([(origin[0], origin[1])]) and size[0] > 0 and size[1] > 0):
            return None
        att = gn.pb_str(sub[4])
        att_key = "attachments/" + att
        if att_key not in names:
            return None
        data = z.read(att_key)

        rotated_warning = False
        if 3 in sub:
            try:
                f3 = {fn: v for fn, wt, v in gn.pb_fields(sub[3])}
                s3 = gn.pb_floats(f3[2]) if 2 in f3 else []
                if len(s3) >= 2 and (abs(s3[0] - size[0]) > 0.5 or abs(s3[1] - size[1]) > 0.5):
                    rotated_warning = True
            except Exception:
                pass

        return {
            "kind": "image",
            "att": att,
            "origin": (float(origin[0]), float(origin[1])),
            "size": (float(size[0]), float(size[1])),
            "data": data,
            "rotated_warning": rotated_warning,
            "is_highlighter": False,
        }
    except Exception:
        return None


# --------------------------------------------------------------------------
# 用紙寸法決定 (§6.1)
# --------------------------------------------------------------------------

def pdf_first_page_dims(blob: bytes) -> tuple[float, float] | None:
    try:
        src = gn.PdfSource(blob)
        pages = src.pages()
        if not pages:
            return None
        box = src.page_parts(pages[0])[3]
        if not box or len(box) < 4:
            return None
        w = abs(float(box[2]) - float(box[0]))
        h = abs(float(box[3]) - float(box[1]))
        if math.isfinite(w) and math.isfinite(h) and w > 0 and h > 0:
            return (w, h)
    except Exception:
        pass
    return None


def resolve_page_dimensions(
    pages: list[dict[str, Any]], warnings: list[str]
) -> list[tuple[float, float]]:
    """各ページの寸法 (w_pt, h_pt) を決定する (§6.1)。"""
    raw_dims: list[tuple[float, float] | None] = []
    for p in pages:
        if p["background"]:
            raw_dims.append(pdf_first_page_dims(p["background"]))
        else:
            raw_dims.append(None)

    valid_dims = [d for d in raw_dims if d is not None]
    if valid_dims:
        most_common = Counter(valid_dims).most_common(1)[0][0]
    else:
        most_common = DEFAULT_PAGE_DIMS
        warnings.append(
            f"背景 PDF が見つからないため既定寸法 {DEFAULT_PAGE_DIMS[0]}×{DEFAULT_PAGE_DIMS[1]} pt を使用しました"
        )

    return [d if d is not None else most_common for d in raw_dims]


# --------------------------------------------------------------------------
# 目次フラット化・循環除去 (§6.10)
# --------------------------------------------------------------------------

def build_outline(
    outline_roots: list[dict[str, Any]], pages_out: list[dict[str, Any]], page_gn_uuids: list[str]
) -> list[dict[str, Any]]:
    page_by_trim = {u[:-1]: p["id"] for u, p in zip(page_gn_uuids, pages_out)}
    page_by_full = {u: p["id"] for u, p in zip(page_gn_uuids, pages_out)}

    flat: list[dict[str, Any]] = []
    seen: set[str] = set()

    def walk(node: dict[str, Any], parent_uuid: str | None) -> None:
        uid = node.get("uuid")
        if not uid or uid in seen:
            return
        seen.add(uid)
        item_id = make_outline_id(uid)
        entry: dict[str, Any] = {
            "id": item_id,
            "title": node.get("title", ""),
        }
        p_raw = node.get("page")
        if p_raw:
            pid = page_by_trim.get(p_raw[:-1]) or page_by_full.get(p_raw)
            if pid:
                entry["pageID"] = pid
        if parent_uuid is not None:
            entry["parentID"] = make_outline_id(parent_uuid)
        flat.append(entry)
        for ch in node.get("children", []):
            walk(ch, uid)

    for root in outline_roots:
        walk(root, None)

    # 循環・欠損親の除去
    ids = {it["id"] for it in flat}
    by_id = {it["id"]: it for it in flat}
    for it in flat:
        pid = it.get("parentID")
        if pid is not None and pid not in ids:
            del it["parentID"]
            continue
        visited = {it["id"]}
        cur = pid
        while cur is not None:
            if cur in visited or cur not in by_id:
                del it["parentID"]
                break
            visited.add(cur)
            cur = by_id[cur].get("parentID")

    return flat


# --------------------------------------------------------------------------
# アーカイブ構築 (§4, §6)
# --------------------------------------------------------------------------

def build_stroke_geometry_from_quad_pts(
    pts_gn: list[tuple[float, float]],
    page_index: int,
    origins: list[tuple[float, float]],
    width_pt: float,
) -> dict[str, Any]:
    """GoodNotes の 2 次ベジェ点列 [p0, c1, p1, c2, p2, ...] を Papyrus StrokeGeometry にする。"""
    wpts = [xf(page_index, p, origins) for p in pts_gn]
    if len(wpts) == 1:
        return make_dot_geometry(wpts[0], width_pt / 2.0)

    cubics = []
    # [p0, c1, p1, c2, p2, ...]
    i = 1
    p_prev = wpts[0]
    while i + 1 < len(wpts):
        c = wpts[i]
        p_next = wpts[i + 1]
        cubics.append(quad_to_cubic(p_prev, c, p_next))
        p_prev = p_next
        i += 2
    if i < len(wpts):
        # 偶数点数で末尾が 1 点余る場合（可変幅ペンなど）は直線で結ぶ
        cubics.append(line_to_cubic(p_prev, wpts[i]))
    return make_curve_block(cubics)


def make_minimal_archive() -> dict[str, Any]:
    """空の A4 1 ページの最小アーカイブ（Step 2 / テスト用）。"""
    cfg = dict(SHARED_PAGE_CONFIG)
    return {
        "version": 1,
        "mode": {"paged": {"_0": dict(cfg)}},
        "content": {
            "version": 1,
            "layers": [{"id": 0, "name": "レイヤー1", "isVisible": True}],
            "strokes": [],
            "pages": [
                {
                    "id": make_page_id("minimal-page-0"),
                    "configuration": dict(cfg),
                    "dimensions": {"width": 595.0, "height": 842.0},
                }
            ],
            "pageConfiguration": dict(cfg),
        },
        "outline": [],
        "pdfAssets": [],
    }


def convert_goodnotes_to_archive(
    source_path: str | Path,
    title: str | None = None,
    width_scale: float = 1.0,
    linearize_color: bool = True,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """GoodNotes ファイルを変換し、(archive, stats) を返す。"""
    src_path = Path(source_path)
    stem = title or src_path.stem
    doc = scan_goodnotes(src_path)
    warnings: list[str] = list(doc["warnings"])
    gn_pages = doc["pages"]

    if not gn_pages:
        raise ValueError("入力 .goodnotes にページがありません")

    dims = resolve_page_dimensions(gn_pages, warnings)
    origins = page_origins(dims)

    # PDF 背景の重複排除 (§6.8)
    pdf_by_sha: dict[str, dict[str, Any]] = {}
    pdf_sizes: list[tuple[str, int]] = []
    pages_out: list[dict[str, Any]] = []
    page_gn_uuids: list[str] = []

    for idx, (p, (w, h)) in enumerate(zip(gn_pages, dims)):
        page_cfg = dict(SHARED_PAGE_CONFIG)
        if p["background"]:
            bg_bytes = p["background"]
            sha = hashlib.sha256(bg_bytes).hexdigest()
            if sha not in pdf_by_sha:
                pid = make_pdf_id(sha)
                name = f"{stem}-{sha[:8]}.pdf"
                pdf_by_sha[sha] = {
                    "id": pid,
                    "name": name,
                    "data": base64.b64encode(bg_bytes).decode("ascii"),
                    "_sha": sha,
                    "_len": len(bg_bytes),
                }
                pdf_sizes.append((name, len(bg_bytes)))
            page_cfg["background"] = {
                "pdf": {"sourceID": pdf_by_sha[sha]["id"], "pageIndex": 0}
            }
        pages_out.append({
            "id": make_page_id(p["uuid"]),
            "configuration": page_cfg,
            "dimensions": {"width": w, "height": h},
        })
        page_gn_uuids.append(p["uuid"])

    pdf_assets = [
        {"id": a["id"], "name": a["name"], "data": a["data"]}
        for a in sorted(pdf_by_sha.values(), key=lambda x: x["id"])
    ]

    # ストローク・図形・画像の変換 (§6.3〜6.7)
    strokes_out: list[dict[str, Any]] = []
    counts = Counter()
    skipped = Counter()
    next_id = 1

    for page_idx, p in enumerate(gn_pages):
        skipped["texts"] += p["texts"]
        skipped["hidden"] += p["hidden"]
        skipped["unknown"] += p["unknown"]
        if p["rotated_images"]:
            warnings.append(
                f"page {page_idx + 1}: 回転付き画像 {p['rotated_images']} 件は回転角 0 で配置しました"
            )

        # B12: マーカーを先に、それ以外を後に（各グループ内は元の順を保つ）
        hl_elems = [e for e in p["elements"] if e.get("is_highlighter")]
        other_elems = [e for e in p["elements"] if not e.get("is_highlighter")]

        for el in hl_elems + other_elems:
            kind = el["kind"]
            if kind in ("pen", "highlighter", "pencil", "variable"):
                w_pt = max(0.001, float(el["width_pt"]) * width_scale)
                geom = build_stroke_geometry_from_quad_pts(
                    el["pts"], page_idx, origins, w_pt
                )
                rec = {
                    "id": {"rawValue": next_id},
                    "drawOrder": next_id,
                    "layerID": 0,
                    "style": {
                        "color": format_ink_color(el["rgb"], linearize=linearize_color),
                        "width": w_pt,
                        "opacity": float(el["opacity"]),
                        "lineStyle": classify_line_style(el.get("dash")),
                    },
                    "inkGeometry": geom,
                    "revision": 0,
                    "erasedIntervals": [],
                    "isVisible": True,
                }
                strokes_out.append(rec)
                counts[kind] += 1
                next_id += 1

            elif kind == "shape-polygon":
                w_pt = max(0.001, float(el["width_pt"]) * width_scale)
                shape, geom = classify_polygon(
                    el["pts"], page_idx, origins, w_pt
                )
                rec = {
                    "id": {"rawValue": next_id},
                    "drawOrder": next_id,
                    "layerID": 0,
                    "style": {
                        "color": format_ink_color(el["rgb"], linearize=linearize_color),
                        "width": w_pt,
                        "opacity": float(el["opacity"]),
                        "lineStyle": "solid",
                    },
                    "inkGeometry": geom,
                    "revision": 0,
                    "erasedIntervals": [],
                    "isVisible": True,
                }
                if shape is not None:
                    rec["shape"] = shape
                strokes_out.append(rec)
                counts["shape"] += 1
                next_id += 1

            elif kind == "curve":
                w_pt = max(0.001, float(el["width_pt"]) * width_scale)
                p0, c, p1 = [xf(page_idx, pt, origins) for pt in el["pts"]]
                geom = make_curve_block([quad_to_cubic(p0, c, p1)])
                rec = {
                    "id": {"rawValue": next_id},
                    "drawOrder": next_id,
                    "layerID": 0,
                    "style": {
                        "color": format_ink_color(el["rgb"], linearize=linearize_color),
                        "width": w_pt,
                        "opacity": float(el["opacity"]),
                        "lineStyle": "solid",
                    },
                    "inkGeometry": geom,
                    "revision": 0,
                    "erasedIntervals": [],
                    "isVisible": True,
                }
                strokes_out.append(rec)
                counts["shape"] += 1
                next_id += 1

            elif kind == "shape-ellipse":
                w_pt = max(0.001, float(el["width_pt"]) * width_scale)
                shape, geom = build_ellipse_shape(
                    el["center"], el["rx"], el["ry"], el["rotation"], page_idx, origins
                )
                rec = {
                    "id": {"rawValue": next_id},
                    "drawOrder": next_id,
                    "layerID": 0,
                    "style": {
                        "color": format_ink_color(el["rgb"], linearize=linearize_color),
                        "width": w_pt,
                        "opacity": float(el["opacity"]),
                        "lineStyle": "solid",
                    },
                    "inkGeometry": geom,
                    "shape": shape,
                    "revision": 0,
                    "erasedIntervals": [],
                    "isVisible": True,
                }
                strokes_out.append(rec)
                counts["shape"] += 1
                next_id += 1

            elif kind == "image":
                w_px, h_px, premul = decode_and_prepare_image(el["data"])
                ox_gn, oy_gn = el["origin"]
                sw_gn, sh_gn = el["size"]
                center_pt = xf(page_idx, (ox_gn + sw_gn / 2.0, oy_gn + sh_gn / 2.0), origins)
                w_pt = sw_gn * GN_TO_PT
                h_pt = sh_gn * GN_TO_PT
                shape = {
                    "kind": "長方形",
                    "center": {"x": center_pt[0], "y": center_pt[1]},
                    "rotation": 0.0,
                    "extent": {"axes": {"_0": {"width": w_pt, "height": h_pt}}},
                    "vertices": [],
                }
                geom = shape_to_geometry(shape)
                rec = {
                    "id": {"rawValue": next_id},
                    "drawOrder": next_id,
                    "layerID": 0,
                    "style": {
                        "color": "black",
                        "width": 1.0,
                        "opacity": 1.0,
                        "lineStyle": "solid",
                    },
                    "inkGeometry": geom,
                    "shape": shape,
                    "image": {
                        "id": make_image_id(el["att"]),
                        "width": w_px,
                        "height": h_px,
                        "bytes": base64.b64encode(premul).decode("ascii"),
                    },
                    "revision": 0,
                    "erasedIntervals": [],
                    "isVisible": True,
                }
                strokes_out.append(rec)
                counts["image"] += 1
                next_id += 1

    outline_out = build_outline(doc["outline_roots"], pages_out, page_gn_uuids)

    shared_cfg = dict(SHARED_PAGE_CONFIG)
    archive: dict[str, Any] = {
        "version": 1,
        "mode": {"paged": {"_0": dict(shared_cfg)}},
        "content": {
            "version": 1,
            "layers": [{"id": 0, "name": "レイヤー1", "isVisible": True}],
            "strokes": strokes_out,
            "pages": pages_out,
            "pageConfiguration": dict(shared_cfg),
        },
        "outline": outline_out,
        "pdfAssets": pdf_assets,
    }

    stats = {
        "note_id": make_note_id(stem),
        "pages": len(pages_out),
        "counts": dict(counts),
        "skipped": dict(skipped),
        "pdf_count": len(pdf_assets),
        "pdf_sizes": pdf_sizes,
        "outline_count": len(outline_out),
        "warnings": warnings,
    }
    return archive, stats


# --------------------------------------------------------------------------
# アーカイブ検証 (§4.3 / Papyrus 復元検証の Python 実装)
# --------------------------------------------------------------------------

def _is_finite_num(v: Any) -> bool:
    return isinstance(v, (int, float)) and not isinstance(v, bool) and math.isfinite(v)


def _is_valid_point(p: Any) -> bool:
    return isinstance(p, dict) and _is_finite_num(p.get("x")) and _is_finite_num(p.get("y"))


def _is_valid_color(c: Any) -> bool:
    if not isinstance(c, str):
        return False
    if c in PALETTE:
        return True
    if c.startswith("rgb:"):
        parts = c[4:].split(",")
        if len(parts) != 3:
            return False
        try:
            vals = [float(x) for x in parts]
        except ValueError:
            return False
        return all(math.isfinite(v) and 0.0 <= v <= 1.0 for v in vals)
    return False


def _is_page_compatible(page_cfg: dict[str, Any], shared_cfg: dict[str, Any]) -> bool:
    for k in ("size", "orientation", "showsSpreads", "scrollDirection"):
        if page_cfg.get(k) != shared_cfg.get(k):
            return False
    bg = page_cfg.get("background")
    if bg == shared_cfg.get("background"):
        return True
    if isinstance(bg, dict) and "pdf" in bg:
        ref = bg["pdf"]
        return isinstance(ref, dict) and isinstance(ref.get("pageIndex"), int) and ref["pageIndex"] >= 0
    return False


def validate_archive(archive: dict[str, Any]) -> list[str]:
    """Papyrus の復元時検証規則 (§4.3 / PAPYRUS_FORMAT.md §7) を検査する。エラーリストを返す。"""
    errors: list[str] = []

    if not isinstance(archive, dict):
        return ["archive must be a dict"]

    # NaN / Infinity 検査
    try:
        json.dumps(archive, allow_nan=False)
    except ValueError as e:
        errors.append(f"non-finite number in JSON: {e}")

    if archive.get("version") != 1:
        errors.append(f"archive.version must be 1, got {archive.get('version')}")

    content = archive.get("content")
    if not isinstance(content, dict):
        errors.append("archive.content missing or not dict")
        return errors

    if content.get("version") != 1:
        errors.append(f"content.version must be 1, got {content.get('version')}")

    # layers
    layers = content.get("layers")
    layer_ids: set[int] = set()
    if not isinstance(layers, list) or len(layers) == 0:
        errors.append("content.layers must be a non-empty list")
    else:
        for i, ly in enumerate(layers):
            lid = ly.get("id") if isinstance(ly, dict) else None
            if not isinstance(lid, int) or isinstance(lid, bool) or lid < 0 or lid >= UINT64_MAX:
                errors.append(f"layers[{i}].id invalid: {lid}")
            elif lid in layer_ids:
                errors.append(f"duplicate layer id: {lid}")
            else:
                layer_ids.add(lid)

    # pages & mode & pageConfiguration
    pages = content.get("pages")
    page_cfg = content.get("pageConfiguration")
    mode = archive.get("mode")
    if not isinstance(pages, list):
        errors.append("content.pages must be a list")
        pages = []

    if isinstance(mode, dict) and "paged" in mode:
        mode_cfg = mode["paged"].get("_0") if isinstance(mode["paged"], dict) else None
        if len(pages) == 0:
            errors.append("paged mode requires non-empty pages")
        if page_cfg is None:
            errors.append("paged mode requires content.pageConfiguration")
        elif mode_cfg != page_cfg:
            errors.append("mode.paged._0 does not match content.pageConfiguration")
    elif isinstance(mode, dict) and "infinite" in mode:
        if len(pages) != 0:
            errors.append("infinite mode requires empty pages")
        if page_cfg is not None:
            errors.append("infinite mode must not have pageConfiguration")
    else:
        errors.append(f"invalid mode: {mode}")

    if (len(pages) == 0) != (page_cfg is None):
        errors.append("pages.isEmpty must match (pageConfiguration == nil)")

    # pdfAssets
    pdf_assets = archive.get("pdfAssets", [])
    pdf_ids: set[str] = set()
    if not isinstance(pdf_assets, list):
        errors.append("pdfAssets must be a list")
    else:
        for i, asset in enumerate(pdf_assets):
            aid = asset.get("id") if isinstance(asset, dict) else None
            if not isinstance(aid, str) or not aid:
                errors.append(f"pdfAssets[{i}].id invalid")
            elif aid in pdf_ids:
                errors.append(f"duplicate pdfAsset id: {aid}")
            else:
                pdf_ids.add(aid)

    # pages check
    page_ids: set[str] = set()
    for i, pg in enumerate(pages):
        if not isinstance(pg, dict):
            errors.append(f"pages[{i}] not a dict")
            continue
        pid = pg.get("id")
        if not isinstance(pid, str) or not pid:
            errors.append(f"pages[{i}].id invalid")
        elif pid in page_ids:
            errors.append(f"duplicate page id: {pid}")
        else:
            page_ids.add(pid)
        dims = pg.get("dimensions")
        if dims is not None:
            if not isinstance(dims, dict) or not _is_finite_num(dims.get("width")) or not _is_finite_num(dims.get("height")):
                errors.append(f"pages[{i}].dimensions non-finite")
            elif dims["width"] <= 0 or dims["height"] <= 0:
                errors.append(f"pages[{i}].dimensions must be positive")
        pcfg = pg.get("configuration")
        if not isinstance(pcfg, dict):
            errors.append(f"pages[{i}].configuration missing")
        elif isinstance(page_cfg, dict):
            if not _is_page_compatible(pcfg, page_cfg):
                errors.append(f"pages[{i}].configuration incompatible with pageConfiguration")
            bg = pcfg.get("background")
            if isinstance(bg, dict) and "pdf" in bg:
                ref = bg["pdf"]
                sid = ref.get("sourceID") if isinstance(ref, dict) else None
                pidx = ref.get("pageIndex") if isinstance(ref, dict) else None
                if sid not in pdf_ids:
                    errors.append(f"pages[{i}] references unknown pdf sourceID: {sid}")
                if not isinstance(pidx, int) or pidx < 0:
                    errors.append(f"pages[{i}] invalid pdf pageIndex: {pidx}")
            elif bg not in VALID_BACKGROUNDS:
                errors.append(f"pages[{i}] invalid background: {bg}")

    # strokes
    strokes = content.get("strokes", [])
    stroke_ids: set[int] = set()
    if not isinstance(strokes, list):
        errors.append("content.strokes must be a list")
    else:
        for i, st in enumerate(strokes):
            if not isinstance(st, dict):
                errors.append(f"strokes[{i}] not a dict")
                continue
            sid_obj = st.get("id")
            sid = sid_obj.get("rawValue") if isinstance(sid_obj, dict) else None
            if not isinstance(sid, int) or isinstance(sid, bool) or sid < 0 or sid >= UINT64_MAX:
                errors.append(f"strokes[{i}].id invalid: {sid_obj}")
            elif sid in stroke_ids:
                errors.append(f"duplicate stroke id: {sid}")
            else:
                stroke_ids.add(sid)

            do = st.get("drawOrder")
            rev = st.get("revision")
            if not isinstance(do, int) or isinstance(do, bool) or do < 0 or do >= UINT64_MAX:
                errors.append(f"strokes[{i}].drawOrder invalid")
            if not isinstance(rev, int) or isinstance(rev, bool) or rev < 0 or rev >= UINT64_MAX:
                errors.append(f"strokes[{i}].revision invalid")
            if st.get("layerID") not in layer_ids:
                errors.append(f"strokes[{i}].layerID {st.get('layerID')} not in layers")
            if st.get("isVisible") is not True:
                errors.append(f"strokes[{i}].isVisible must be true")

            style = st.get("style")
            if not isinstance(style, dict):
                errors.append(f"strokes[{i}].style missing")
            else:
                if not _is_valid_color(style.get("color")):
                    errors.append(f"strokes[{i}].style.color invalid: {style.get('color')}")
                w = style.get("width")
                if not _is_finite_num(w) or w <= 0:
                    errors.append(f"strokes[{i}].style.width invalid: {w}")
                op = style.get("opacity")
                if not _is_finite_num(op) or not (0.0 <= op <= 1.0):
                    errors.append(f"strokes[{i}].style.opacity invalid: {op}")
                ls = style.get("lineStyle", "solid")
                if ls not in VALID_LINE_STYLES:
                    errors.append(f"strokes[{i}].style.lineStyle invalid: {ls}")

            geom = st.get("inkGeometry")
            if not isinstance(geom, dict):
                errors.append(f"strokes[{i}].inkGeometry missing")
            elif "curves" in geom:
                blk = geom["curves"].get("_0") if isinstance(geom["curves"], dict) else None
                if not isinstance(blk, dict) or not _is_valid_point(blk.get("localOrigin")):
                    errors.append(f"strokes[{i}].inkGeometry.curves._0 invalid")
                else:
                    crvs = blk.get("curves", [])
                    if not isinstance(crvs, list):
                        errors.append(f"strokes[{i}] curves not a list")
                    else:
                        for j, c in enumerate(crvs):
                            if not isinstance(c, dict) or not all(_is_valid_point(c.get(k)) for k in ("p0", "p1", "p2", "p3")):
                                errors.append(f"strokes[{i}].curves[{j}] has invalid point")
                                break
            elif "dot" in geom:
                dot = geom["dot"]
                if not isinstance(dot, dict) or not _is_valid_point(dot.get("center")) or not _is_finite_num(dot.get("radius")) or dot["radius"] < 0:
                    errors.append(f"strokes[{i}].inkGeometry.dot invalid")
            else:
                errors.append(f"strokes[{i}].inkGeometry unknown variant")

            if "shape" in st:
                sh = st["shape"]
                if not isinstance(sh, dict) or sh.get("kind") not in VALID_SHAPE_KINDS:
                    errors.append(f"strokes[{i}].shape invalid kind")
                elif not _is_valid_point(sh.get("center")) or not _is_finite_num(sh.get("rotation")):
                    errors.append(f"strokes[{i}].shape invalid center/rotation")

            if "image" in st:
                img = st["image"]
                if not isinstance(img, dict):
                    errors.append(f"strokes[{i}].image not a dict")
                else:
                    iw, ih = img.get("width"), img.get("height")
                    if not isinstance(iw, int) or not isinstance(ih, int) or not (1 <= iw <= MAX_IMAGE_DIM and 1 <= ih <= MAX_IMAGE_DIM):
                        errors.append(f"strokes[{i}].image dimensions out of range: {iw}x{ih}")
                    else:
                        try:
                            raw_px = base64.b64decode(img.get("bytes", ""), validate=True)
                            if len(raw_px) != iw * ih * 4:
                                errors.append(
                                    f"strokes[{i}].image bytes length {len(raw_px)} != {iw * ih * 4}"
                                )
                        except Exception as e:
                            errors.append(f"strokes[{i}].image invalid base64: {e}")

    # outline
    outline = archive.get("outline", [])
    if not isinstance(outline, list):
        errors.append("outline must be a list")
    else:
        o_ids: set[str] = set()
        parents: dict[str, str | None] = {}
        for i, item in enumerate(outline):
            if not isinstance(item, dict):
                errors.append(f"outline[{i}] not a dict")
                continue
            oid = item.get("id")
            if not isinstance(oid, str) or not oid:
                errors.append(f"outline[{i}].id invalid")
            elif oid in o_ids:
                errors.append(f"duplicate outline id: {oid}")
            else:
                o_ids.add(oid)
                parents[oid] = item.get("parentID")
        for oid, pid in parents.items():
            visited = {oid}
            cur = pid
            while cur is not None:
                if cur not in o_ids:
                    errors.append(f"outline item {oid} references missing parentID {cur}")
                    break
                if cur in visited:
                    errors.append(f"outline cycle detected at {oid}")
                    break
                visited.add(cur)
                cur = parents.get(cur)

    return errors


# --------------------------------------------------------------------------
# 構造比較 (--verify, §10)
# --------------------------------------------------------------------------

def _eval_quad(p0: tuple[float, float], c: tuple[float, float], p1: tuple[float, float], t: float) -> tuple[float, float]:
    u = 1.0 - t
    return (
        u * u * p0[0] + 2.0 * u * t * c[0] + t * t * p1[0],
        u * u * p0[1] + 2.0 * u * t * c[1] + t * t * p1[1],
    )


def _eval_cubic(
    p0: tuple[float, float], p1: tuple[float, float], p2: tuple[float, float], p3: tuple[float, float], t: float
) -> tuple[float, float]:
    u = 1.0 - t
    return (
        u**3 * p0[0] + 3 * u**2 * t * p1[0] + 3 * u * t**2 * p2[0] + t**3 * p3[0],
        u**3 * p0[1] + 3 * u**2 * t * p1[1] + 3 * u * t**2 * p2[1] + t**3 * p3[1],
    )


def _stroke_world_cubics(stroke: dict[str, Any]) -> list[tuple[tuple[float, float], tuple[float, float], tuple[float, float], tuple[float, float]]]:
    geom = stroke["inkGeometry"]
    if "curves" not in geom:
        return []
    blk = geom["curves"]["_0"]
    ox = blk["localOrigin"]["x"]
    oy = blk["localOrigin"]["y"]
    out = []
    for c in blk["curves"]:
        out.append((
            (c["p0"]["x"] + ox, c["p0"]["y"] + oy),
            (c["p1"]["x"] + ox, c["p1"]["y"] + oy),
            (c["p2"]["x"] + ox, c["p2"]["y"] + oy),
            (c["p3"]["x"] + ox, c["p3"]["y"] + oy),
        ))
    return out


def verify_papyrus_against_source(
    papyrus_path: str | Path,
    source_path: str | Path,
    width_scale: float = 1.0,
    linearize_color: bool = True,
) -> dict[str, Any]:
    """生成された .papyrus と元の .goodnotes を構造・数値比較する (§10)。"""
    raw_bytes = Path(papyrus_path).read_bytes()
    archive, was_compressed = decode_envelope(raw_bytes)
    schema_errors = validate_archive(archive)

    src_doc = scan_goodnotes(source_path)
    gn_pages = src_doc["pages"]
    warnings: list[str] = []
    expected_dims = resolve_page_dimensions(gn_pages, warnings)
    origins = page_origins(expected_dims)

    diffs: list[str] = []
    max_coord_err = 0.0
    max_dim_err = 0.0
    max_width_err = 0.0
    max_shape_err = 0.0
    max_img_err = 0.0

    # 1. ページ数・順序・UUID・寸法
    out_pages = archive["content"]["pages"]
    if len(out_pages) != len(gn_pages):
        diffs.append(f"page count mismatch: out={len(out_pages)} vs src={len(gn_pages)}")
    else:
        for i, (op, gp, edim) in enumerate(zip(out_pages, gn_pages, expected_dims)):
            exp_id = make_page_id(gp["uuid"])
            if op["id"] != exp_id:
                diffs.append(f"page[{i}] id mismatch: {op['id']} != {exp_id}")
            d = op.get("dimensions", {})
            ew = abs(d.get("width", 0.0) - edim[0])
            eh = abs(d.get("height", 0.0) - edim[1])
            max_dim_err = max(max_dim_err, ew, eh)
            if ew > 1e-6 or eh > 1e-6:
                diffs.append(f"page[{i}] dim mismatch: ({d.get('width')},{d.get('height')}) vs {edim}")

    # 2. PDF 背景ハッシュ一致
    pdf_sha_by_id = {
        a["id"]: hashlib.sha256(base64.b64decode(a["data"])).hexdigest()
        for a in archive.get("pdfAssets", [])
    }
    for i, (op, gp) in enumerate(zip(out_pages, gn_pages)):
        bg = op["configuration"]["background"]
        if gp["background"]:
            exp_sha = hashlib.sha256(gp["background"]).hexdigest()
            if not (isinstance(bg, dict) and "pdf" in bg):
                diffs.append(f"page[{i}] missing pdf background")
            else:
                got_sha = pdf_sha_by_id.get(bg["pdf"]["sourceID"])
                if got_sha != exp_sha:
                    diffs.append(f"page[{i}] pdf sha mismatch: {got_sha} != {exp_sha}")
        else:
            if bg != "blank":
                diffs.append(f"page[{i}] expected blank background, got {bg}")

    # 3. ストローク・図形・画像の比較（出力順に対応付け）
    expected_items: list[tuple[int, dict[str, Any]]] = []
    for page_idx, gp in enumerate(gn_pages):
        hl = [e for e in gp["elements"] if e.get("is_highlighter")]
        other = [e for e in gp["elements"] if not e.get("is_highlighter")]
        for e in hl + other:
            expected_items.append((page_idx, e))

    out_strokes = archive["content"]["strokes"]
    if len(out_strokes) != len(expected_items):
        diffs.append(f"stroke count mismatch: out={len(out_strokes)} vs src={len(expected_items)}")
    else:
        ts = (0.0, 0.25, 0.5, 0.75, 1.0)
        for idx, (st, (page_idx, el)) in enumerate(zip(out_strokes, expected_items)):
            kind = el["kind"]
            if kind in ("pen", "highlighter", "pencil", "variable"):
                # style
                exp_color = format_ink_color(el["rgb"], linearize=linearize_color)
                exp_ls = classify_line_style(el.get("dash"))
                exp_w = max(0.001, float(el["width_pt"]) * width_scale)
                w_err = abs(st["style"]["width"] - exp_w)
                max_width_err = max(max_width_err, w_err)
                if w_err > 1e-6:
                    diffs.append(f"stroke[{idx}] width mismatch: {st['style']['width']} vs {exp_w}")
                if st["style"]["color"] != exp_color:
                    diffs.append(f"stroke[{idx}] color mismatch: {st['style']['color']} vs {exp_color}")
                if abs(st["style"]["opacity"] - el["opacity"]) > 1e-6:
                    diffs.append(f"stroke[{idx}] opacity mismatch")
                if st["style"]["lineStyle"] != exp_ls:
                    diffs.append(f"stroke[{idx}] lineStyle mismatch: {st['style']['lineStyle']} vs {exp_ls}")

                # 座標往復検証: 3 次ベジェを逆変換して元の 2 次ベジェと比較
                pts = el["pts"]
                if len(pts) == 1:
                    dot = st["inkGeometry"].get("dot")
                    if not dot:
                        diffs.append(f"stroke[{idx}] expected dot geometry")
                    else:
                        gx, gy = inv_xf(page_idx, (dot["center"]["x"], dot["center"]["y"]), origins)
                        err = math.hypot(gx - pts[0][0], gy - pts[0][1])
                        max_coord_err = max(max_coord_err, err)
                        if err > 1e-4:
                            diffs.append(f"stroke[{idx}] dot coord err {err}")
                else:
                    cubics = _stroke_world_cubics(st)
                    seg_idx = 0
                    i = 1
                    p_prev = pts[0]
                    while i + 1 < len(pts):
                        if seg_idx >= len(cubics):
                            diffs.append(f"stroke[{idx}] missing cubic segment {seg_idx}")
                            break
                        c_pt = pts[i]
                        p_next = pts[i + 1]
                        w0, w1, w2, w3 = cubics[seg_idx]
                        g0 = inv_xf(page_idx, w0, origins)
                        g1 = inv_xf(page_idx, w1, origins)
                        g2 = inv_xf(page_idx, w2, origins)
                        g3 = inv_xf(page_idx, w3, origins)
                        for t in ts:
                            q_pt = _eval_quad(p_prev, c_pt, p_next, t)
                            c_eval = _eval_cubic(g0, g1, g2, g3, t)
                            err = math.hypot(q_pt[0] - c_eval[0], q_pt[1] - c_eval[1])
                            max_coord_err = max(max_coord_err, err)
                            if err > 1e-4:
                                diffs.append(f"stroke[{idx}] seg {seg_idx} t={t} err={err:.6g}")
                                break
                        p_prev = p_next
                        i += 2
                        seg_idx += 1

            elif kind == "curve":
                cubics = _stroke_world_cubics(st)
                if len(cubics) != 1:
                    diffs.append(f"stroke[{idx}] curve expected 1 cubic, got {len(cubics)}")
                else:
                    w0, w1, w2, w3 = cubics[0]
                    g0 = inv_xf(page_idx, w0, origins)
                    g1 = inv_xf(page_idx, w1, origins)
                    g2 = inv_xf(page_idx, w2, origins)
                    g3 = inv_xf(page_idx, w3, origins)
                    p0, c_pt, p1 = el["pts"]
                    for t in ts:
                        q_pt = _eval_quad(p0, c_pt, p1, t)
                        c_eval = _eval_cubic(g0, g1, g2, g3, t)
                        err = math.hypot(q_pt[0] - c_eval[0], q_pt[1] - c_eval[1])
                        max_coord_err = max(max_coord_err, err)
                        if err > 1e-4:
                            diffs.append(f"stroke[{idx}] curve t={t} err={err:.6g}")
                            break

            elif kind == "shape-polygon":
                exp_shape, _ = classify_polygon(el["pts"], page_idx, origins, el["width_pt"])
                got_shape = st.get("shape")
                if (exp_shape is None) != (got_shape is None):
                    diffs.append(f"stroke[{idx}] shape presence mismatch")
                elif exp_shape is not None:
                    if got_shape["kind"] != exp_shape["kind"]:
                        diffs.append(f"stroke[{idx}] shape kind mismatch: {got_shape['kind']} vs {exp_shape['kind']}")
                    ce = math.hypot(
                        got_shape["center"]["x"] - exp_shape["center"]["x"],
                        got_shape["center"]["y"] - exp_shape["center"]["y"],
                    )
                    re = abs(got_shape["rotation"] - exp_shape["rotation"])
                    max_shape_err = max(max_shape_err, ce, re)
                    if ce > 1e-4 or re > 1e-4:
                        diffs.append(f"stroke[{idx}] shape center/rot err: {ce}, {re}")

            elif kind == "shape-ellipse":
                exp_shape, _ = build_ellipse_shape(
                    el["center"], el["rx"], el["ry"], el["rotation"], page_idx, origins
                )
                got_shape = st.get("shape")
                if not got_shape or got_shape["kind"] != exp_shape["kind"]:
                    diffs.append(f"stroke[{idx}] ellipse kind mismatch")
                else:
                    ce = math.hypot(
                        got_shape["center"]["x"] - exp_shape["center"]["x"],
                        got_shape["center"]["y"] - exp_shape["center"]["y"],
                    )
                    re = abs(got_shape["rotation"] - exp_shape["rotation"])
                    max_shape_err = max(max_shape_err, ce, re)
                    if ce > 1e-4 or re > 1e-4:
                        diffs.append(f"stroke[{idx}] ellipse center/rot err: {ce}, {re}")

            elif kind == "image":
                img = st.get("image")
                sh = st.get("shape")
                if not img or not sh:
                    diffs.append(f"stroke[{idx}] image missing image/shape")
                else:
                    ox_gn, oy_gn = el["origin"]
                    sw_gn, sh_gn = el["size"]
                    exp_c = xf(page_idx, (ox_gn + sw_gn / 2.0, oy_gn + sh_gn / 2.0), origins)
                    exp_w = sw_gn * GN_TO_PT
                    exp_h = sh_gn * GN_TO_PT
                    ce = math.hypot(sh["center"]["x"] - exp_c[0], sh["center"]["y"] - exp_c[1])
                    sz = sh["extent"]["axes"]["_0"]
                    we = abs(sz["width"] - exp_w)
                    he = abs(sz["height"] - exp_h)
                    max_img_err = max(max_img_err, ce, we, he)
                    if ce > 1e-4 or we > 1e-4 or he > 1e-4:
                        diffs.append(f"stroke[{idx}] image placement err: {ce}, {we}, {he}")
                    w_px, h_px, _ = decode_and_prepare_image(el["data"])
                    if img["width"] != w_px or img["height"] != h_px:
                        diffs.append(f"stroke[{idx}] image pixel size mismatch: {img['width']}x{img['height']} vs {w_px}x{h_px}")

    # 4. 目次比較
    page_gn_uuids = [gp["uuid"] for gp in gn_pages]
    exp_outline = build_outline(src_doc["outline_roots"], out_pages, page_gn_uuids)
    got_outline = archive.get("outline", [])
    if got_outline != exp_outline:
        diffs.append(f"outline mismatch: out={len(got_outline)} vs exp={len(exp_outline)}")

    return {
        "ok": len(schema_errors) == 0 and len(diffs) == 0,
        "compressed": was_compressed,
        "schema_errors": schema_errors,
        "diffs": diffs,
        "max_coord_err": max_coord_err,
        "max_dim_err": max_dim_err,
        "max_width_err": max_width_err,
        "max_shape_err": max_shape_err,
        "max_img_err": max_img_err,
        "pages": len(out_pages),
        "strokes": len(out_strokes),
        "outline": len(got_outline),
        "pdf_assets": len(archive.get("pdfAssets", [])),
    }


# --------------------------------------------------------------------------
# レポート整形 (§8)
# --------------------------------------------------------------------------

def _fmt_size(n: int) -> str:
    if n >= 1024 * 1024:
        return f"{n / (1024 * 1024):.2f} MB"
    if n >= 1024:
        return f"{n / 1024:.1f} KB"
    return f"{n} B"


def format_report(
    input_path: str | Path,
    output_path: str | Path,
    out_bytes: int,
    is_compressed: bool,
    stats: dict[str, Any],
    validation_errors: list[str],
) -> str:
    c = stats["counts"]
    sk = stats["skipped"]
    total_strokes = sum(c.get(k, 0) for k in ("pen", "highlighter", "variable", "pencil", "shape"))
    comp_label = "compressed" if is_compressed else "uncompressed"
    pdf_detail = " / ".join(f"{name} {_fmt_size(sz)}" for name, sz in stats["pdf_sizes"])
    pdf_line = f"PDF: {stats['pdf_count']}" + (f" ({pdf_detail})" if pdf_detail else "")
    lines = [
        f"入力: {input_path}",
        f"出力: {output_path} ({_fmt_size(out_bytes)}, {comp_label})",
        f"ページ: {stats['pages']}",
        (
            f"ストローク: {total_strokes} "
            f"(ペン {c.get('pen', 0)} / マーカー {c.get('highlighter', 0)} / "
            f"可変幅 {c.get('variable', 0)} / 鉛筆 {c.get('pencil', 0)} / 図形 {c.get('shape', 0)})"
        ),
        f"画像: {c.get('image', 0)}",
        pdf_line,
        f"目次: {stats['outline_count']} 項目",
        f"スキップ: テキスト {sk.get('texts', 0)}, 非表示 {sk.get('hidden', 0)}, 不明 {sk.get('unknown', 0)}",
        f"検証: {'OK' if not validation_errors else f'NG ({len(validation_errors)} 件)'}",
    ]
    for w in stats.get("warnings", []):
        lines.append(f"警告: {w}")
    for err in validation_errors[:10]:
        lines.append(f"エラー: {err}")
    return "\n".join(lines)


# --------------------------------------------------------------------------
# CLI (§8)
# --------------------------------------------------------------------------

def build_arg_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description="GoodNotes 6 (.goodnotes) を Papyrus (.papyrus) に変換します。"
    )
    p.add_argument("input", nargs="?", help="入力 .goodnotes ファイル")
    p.add_argument("-o", "--output", help="出力 .papyrus パス（既定: <note_id>.papyrus）")
    p.add_argument("--title", help="ファイル名の代わりのノート名（PDF アセット名・UUID 導出に使用）")
    p.add_argument(
        "--uuid-filename",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="出力ファイル名を <note_id>.papyrus にする（既定: 有効。--no-uuid-filename で <stem>.papyrus）",
    )
    p.add_argument(
        "--width-scale",
        type=float,
        default=1.0,
        help="線幅の微調整倍率（既定: 1.0、GoodNotes→pt の 6/11 変換後に適用）",
    )
    p.add_argument(
        "--srgb-to-linear",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="Papyrus Metal 描画 (.bgra8Unorm_srgb) 向けに sRGB→リニア変換を行う（既定: 有効）",
    )
    p.add_argument("--uncompressed", action="store_true", help="生 JSON のまま書き出す")
    p.add_argument("--debug-json", help="展開後の JSON を指定パスに保存する")
    p.add_argument("--report", help="レポートを指定パスに保存する")
    p.add_argument("--verify", metavar="OUT.papyrus", help="構造比較モード: 検証対象の .papyrus")
    p.add_argument("--source", metavar="INPUT.goodnotes", help="構造比較モード: 元の .goodnotes")
    return p


def main(argv: list[str] | None = None) -> int:
    parser = build_arg_parser()
    args = parser.parse_args(argv)

    if args.verify:
        if not args.source:
            parser.error("--verify には --source INPUT.goodnotes が必要です")
        res = verify_papyrus_against_source(
            args.verify,
            args.source,
            width_scale=args.width_scale,
            linearize_color=args.srgb_to_linear,
        )
        lines = [
            f"検証対象: {args.verify}",
            f"参照元:   {args.source}",
            f"結果:     {'OK' if res['ok'] else 'NG'}",
            f"ページ: {res['pages']} / ストローク: {res['strokes']} / PDF: {res['pdf_assets']} / 目次: {res['outline']}",
            (
                f"最大誤差: 座標 {res['max_coord_err']:.3e} (GN) / "
                f"寸法 {res['max_dim_err']:.3e} pt / 幅 {res['max_width_err']:.3e} pt / "
                f"図形 {res['max_shape_err']:.3e} / 画像 {res['max_img_err']:.3e}"
            ),
        ]
        if res["schema_errors"]:
            lines.append(f"スキーマエラー ({len(res['schema_errors'])} 件):")
            for e in res["schema_errors"][:10]:
                lines.append(f"  - {e}")
        if res["diffs"]:
            lines.append(f"差分 ({len(res['diffs'])} 件):")
            for d in res["diffs"][:10]:
                lines.append(f"  - {d}")
        print("\n".join(lines), file=sys.stderr)
        return 0 if res["ok"] else 1

    if not args.input:
        parser.error("入力 .goodnotes ファイルを指定してください")

    in_path = Path(args.input)
    stem = args.title or in_path.stem
    archive, stats = convert_goodnotes_to_archive(
        in_path,
        title=args.title,
        width_scale=args.width_scale,
        linearize_color=args.srgb_to_linear,
    )
    validation_errors = validate_archive(archive)

    if args.output:
        out_path = Path(args.output)
    elif args.uuid_filename:
        out_path = Path(f"{stats['note_id']}.papyrus")
    else:
        out_path = Path(f"{stem}.papyrus")

    out_path.parent.mkdir(parents=True, exist_ok=True)
    data, is_compressed = encode_envelope(archive, uncompressed=args.uncompressed)
    out_path.write_bytes(data)

    if args.debug_json:
        dbg_path = Path(args.debug_json)
        dbg_path.parent.mkdir(parents=True, exist_ok=True)
        dbg_path.write_text(
            json.dumps(archive, ensure_ascii=False, indent=2, allow_nan=False),
            encoding="utf-8",
        )

    report = format_report(in_path, out_path, len(data), is_compressed, stats, validation_errors)
    print(report, file=sys.stderr)
    if args.report:
        rep_path = Path(args.report)
        rep_path.parent.mkdir(parents=True, exist_ok=True)
        rep_path.write_text(report + "\n", encoding="utf-8")

    return 0 if not validation_errors else 1


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""test_goodnotes2papyrus.py — goodnotes2papyrus.py の単体テスト (計画書 §11)。"""

from __future__ import annotations

import base64
import copy
import io
import json
import math
import shutil
import struct
import subprocess
import tempfile
import unittest
import zlib
from pathlib import Path

import goodnotes2papyrus as gp


def _make_test_png(width: int, height: int, rgba: tuple[int, int, int, int]) -> bytes:
    """テスト用の単色 PNG バイト列を生成する（Pillow なしでも動作）。"""
    r, g, b, a = rgba
    if gp.HAS_PILLOW:
        from PIL import Image
        im = Image.new("RGBA", (width, height), (r, g, b, a))
        buf = io.BytesIO()
        im.save(buf, format="PNG")
        return buf.getvalue()
    # 最小限の純 Python PNG エンコーダ
    def chunk(ctype: bytes, data: bytes) -> bytes:
        c = ctype + data
        return struct.pack(">I", len(data)) + c + struct.pack(">I", zlib.crc32(c) & 0xFFFFFFFF)

    ihdr = struct.pack(">IIBBBBB", width, height, 8, 6, 0, 0, 0)
    row = b"\x00" + bytes([r, g, b, a]) * width
    idat = zlib.compress(row * height, 1)
    return (
        b"\x89PNG\r\n\x1a\n"
        + chunk(b"IHDR", ihdr)
        + chunk(b"IDAT", idat)
        + chunk(b"IEND", b"")
    )


class TestGoodnotes2Papyrus(unittest.TestCase):
    # 1. エンベロープ往復（圧縮 / 生）
    def test_01_envelope_roundtrip(self):
        arch = gp.make_minimal_archive()
        # 圧縮版
        comp_bytes, is_comp = gp.encode_envelope(arch, uncompressed=False)
        self.assertTrue(is_comp)
        decoded, was_comp = gp.decode_envelope(comp_bytes)
        self.assertTrue(was_comp)
        self.assertEqual(decoded, arch)

        # 生 JSON 版（強制）
        raw_bytes, is_comp_raw = gp.encode_envelope(arch, uncompressed=True)
        self.assertFalse(is_comp_raw)
        self.assertFalse(raw_bytes.startswith(b"PAPYRUS"))
        decoded_raw, was_comp_raw = gp.decode_envelope(raw_bytes)
        self.assertFalse(was_comp_raw)
        self.assertEqual(decoded_raw, arch)

        # 256 バイト未満は自動的に生 JSON
        tiny = {"a": 1}
        tiny_bytes, tiny_comp = gp.encode_envelope(tiny)
        self.assertFalse(tiny_comp)
        self.assertEqual(gp.decode_envelope(tiny_bytes)[0], tiny)

    # 2. ヘッダーの長さとバージョン
    def test_02_envelope_header_length_and_version(self):
        arch = gp.make_minimal_archive()
        raw = json.dumps(arch, ensure_ascii=False, separators=(",", ":"), allow_nan=False).encode("utf-8")
        comp_bytes, is_comp = gp.encode_envelope(arch)
        self.assertTrue(is_comp)
        self.assertEqual(comp_bytes[:7], b"PAPYRUS")
        self.assertEqual(comp_bytes[7], 1)
        uncompressed_len = struct.unpack("<Q", comp_bytes[8:16])[0]
        self.assertEqual(uncompressed_len, len(raw))
        self.assertEqual(zlib.decompress(comp_bytes[16:]), raw)

        # 破損ヘッダー・不正バージョン
        with self.assertRaises(ValueError):
            gp.decode_envelope(b"PAPYRUS\x01short")
        with self.assertRaises(ValueError):
            gp.decode_envelope(b"PAPYRUS\x02" + comp_bytes[8:])

    # 3. 2 次→3 次の端点一致と接線
    def test_03_quad_to_cubic_endpoints_and_tangents(self):
        p0 = (10.0, 20.0)
        c = (50.0, 100.0)
        p1 = (110.0, 30.0)
        b0, b1, b2, b3 = gp.quad_to_cubic(p0, c, p1)
        self.assertEqual(b0, p0)
        self.assertEqual(b3, p1)
        # 始点接線: Q'(0) = 2(c - p0), C'(0) = 3(b1 - b0)
        self.assertAlmostEqual(3 * (b1[0] - b0[0]), 2 * (c[0] - p0[0]), places=10)
        self.assertAlmostEqual(3 * (b1[1] - b0[1]), 2 * (c[1] - p0[1]), places=10)
        # 終点接線: Q'(1) = 2(p1 - c), C'(1) = 3(b3 - b2)
        self.assertAlmostEqual(3 * (b3[0] - b2[0]), 2 * (p1[0] - c[0]), places=10)
        self.assertAlmostEqual(3 * (b3[1] - b2[1]), 2 * (p1[1] - c[1]), places=10)
        # 中間点一致
        for t in (0.0, 0.25, 0.5, 0.75, 1.0):
            qp = gp._eval_quad(p0, c, p1, t)
            cp = gp._eval_cubic(b0, b1, b2, b3, t)
            self.assertAlmostEqual(qp[0], cp[0], places=10)
            self.assertAlmostEqual(qp[1], cp[1], places=10)

    # 4. xf のページ 0/1/2、混合サイズの中央寄せ
    def test_04_xf_pages_and_mixed_centering(self):
        dims = [(400.0, 600.0), (600.0, 500.0), (500.0, 700.0)]
        origins = gp.page_origins(dims)
        # max_w = 600
        self.assertEqual(origins[0], (100.0, 0.0))
        self.assertEqual(origins[1], (0.0, 640.0))
        self.assertEqual(origins[2], (50.0, 1180.0))

        # GoodNotes (110, 220) -> pt (60, 120)
        for pidx, (ex, ey) in enumerate([(160.0, 120.0), (60.0, 760.0), (110.0, 1300.0)]):
            gx, gy = gp.xf(pidx, (110.0, 220.0), origins)
            self.assertAlmostEqual(gx, ex, places=10)
            self.assertAlmostEqual(gy, ey, places=10)

        # 逆変換の往復
        for pidx in range(3):
            pt = gp.xf(pidx, (123.4, 567.8), origins)
            back = gp.inv_xf(pidx, pt, origins)
            self.assertAlmostEqual(back[0], 123.4, places=10)
            self.assertAlmostEqual(back[1], 567.8, places=10)

    # 5. localOrigin の相対化
    def test_05_local_origin_relativization(self):
        cubics = [
            ((120.0, 250.0), (130.0, 200.0), (150.0, 260.0), (160.0, 240.0)),
            ((160.0, 240.0), (110.0, 270.0), (140.0, 210.0), (170.0, 220.0)),
        ]
        geom = gp.make_curve_block(cubics)
        blk = geom["curves"]["_0"]
        self.assertEqual(blk["localOrigin"], {"x": 110.0, "y": 200.0})
        # 全相対座標が >= 0 で、実座標に復元できる
        for orig, rel in zip(cubics, blk["curves"]):
            for k, opt in zip(("p0", "p1", "p2", "p3"), orig):
                self.assertGreaterEqual(rel[k]["x"], 0.0)
                self.assertGreaterEqual(rel[k]["y"], 0.0)
                self.assertAlmostEqual(rel[k]["x"] + blk["localOrigin"]["x"], opt[0], places=10)
                self.assertAlmostEqual(rel[k]["y"] + blk["localOrigin"]["y"], opt[1], places=10)

    # 6. 色のパレット一致・カスタム・黒（アルファのみ）
    def test_06_color_palette_custom_and_black_alpha_only(self):
        # パレット一致
        self.assertEqual(gp.format_ink_color((0.0, 0.0, 0.0)), "black")
        self.assertEqual(gp.format_ink_color((0.08, 0.30, 0.95)), "blue")
        self.assertEqual(gp.format_ink_color((0.90, 0.08, 0.10)), "red")
        self.assertEqual(gp.format_ink_color((1.0, 0.88, 0.0)), "yellow")
        self.assertEqual(gp.format_ink_color((0.20, 0.85, 0.30)), "green")
        self.assertEqual(gp.format_ink_color((1.0, 0.25, 0.55)), "pink")
        self.assertEqual(gp.format_ink_color((0.0, 0.75, 1.0)), "cyan")
        # 許容差 1e-6 以内
        self.assertEqual(gp.format_ink_color((0.08 + 5e-7, 0.30, 0.95)), "blue")

        # カスタム色
        self.assertTrue(gp.format_ink_color((0.12, 0.34, 0.56)).startswith("rgb:"))

        # 黒（アルファのみ）とクランプ (0.05〜1.0)
        rgb, op = gp.color_style([0.5])
        self.assertEqual(rgb, (0.0, 0.0, 0.0))
        self.assertAlmostEqual(op, 0.5)
        rgb2, op2 = gp.color_style([])
        self.assertEqual(rgb2, (0.0, 0.0, 0.0))
        self.assertAlmostEqual(op2, 1.0)
        _, op_low = gp.color_style([0.0, 0.0, 0.0, 0.01])
        self.assertAlmostEqual(op_low, 0.05)

    # 7. 破線/点線の判定
    def test_07_line_style_classification(self):
        self.assertEqual(gp.classify_line_style(None), "solid")
        self.assertEqual(gp.classify_line_style([]), "solid")
        self.assertEqual(gp.classify_line_style([0.0, 10.39]), "dotted")
        self.assertEqual(gp.classify_line_style([1e-7, 8.0]), "dotted")
        self.assertEqual(gp.classify_line_style([15.59, 20.79]), "dashed")

    # 8. 図形分類（直線・長方形・三角形・楕円・回転長方形）
    def test_08_shape_classification(self):
        origins = [(0.0, 0.0)]

        # 直線
        sh_line, _ = gp.classify_polygon([(0.0, 0.0), (110.0, 0.0)], 0, origins, 2.0)
        self.assertEqual(sh_line["kind"], "直線")
        self.assertEqual(len(sh_line["vertices"]), 2)

        # 三角形（末尾重複付き 4 点で来るケース）
        sh_tri, _ = gp.classify_polygon(
            [(0.0, 0.0), (110.0, 0.0), (55.0, 110.0), (0.0, 0.0)], 0, origins, 2.0
        )
        self.assertEqual(sh_tri["kind"], "三角形")
        self.assertEqual(len(sh_tri["vertices"]), 3)

        # 軸平行長方形
        sh_rect, _ = gp.classify_polygon(
            [(10.0, 20.0), (120.0, 20.0), (120.0, 75.0), (10.0, 75.0), (10.0, 20.0)],
            0, origins, 2.0,
        )
        self.assertEqual(sh_rect["kind"], "長方形")
        self.assertAlmostEqual(sh_rect["rotation"], 0.0, places=6)
        self.assertAlmostEqual(sh_rect["extent"]["axes"]["_0"]["width"], 60.0, places=5)
        self.assertAlmostEqual(sh_rect["extent"]["axes"]["_0"]["height"], 30.0, places=5)

        # 回転長方形 (30 度)
        ang = math.radians(30.0)
        cx, cy = 200.0, 200.0
        hw, hh = 55.0, 22.0
        rot_pts = []
        for lx, ly in [(-hw, -hh), (hw, -hh), (hw, hh), (-hw, hh)]:
            rx = cx + math.cos(ang) * lx - math.sin(ang) * ly
            ry = cy + math.sin(ang) * lx + math.cos(ang) * ly
            rot_pts.append((rx, ry))
        rot_pts.append(rot_pts[0])
        sh_rrect, _ = gp.classify_polygon(rot_pts, 0, origins, 2.0)
        self.assertEqual(sh_rrect["kind"], "長方形")
        self.assertAlmostEqual(sh_rrect["rotation"], ang, places=5)

        # 円・楕円
        sh_circ, _ = gp.build_ellipse_shape((110.0, 110.0), 55.0, 55.0, 0.0, 0, origins)
        self.assertEqual(sh_circ["kind"], "円")
        self.assertAlmostEqual(sh_circ["extent"]["circleRadius"]["_0"], 30.0, places=6)

        sh_ell, _ = gp.build_ellipse_shape((110.0, 110.0), 55.0, 27.5, 0.5, 0, origins)
        self.assertEqual(sh_ell["kind"], "楕円")
        self.assertAlmostEqual(sh_ell["rotation"], 0.5, places=6)
        self.assertAlmostEqual(sh_ell["extent"]["axes"]["_0"]["width"], 60.0, places=6)
        self.assertAlmostEqual(sh_ell["extent"]["axes"]["_0"]["height"], 30.0, places=6)

    # 9. 楕円 32 分割の始点/終点
    def test_09_ellipse_32_segments_closure(self):
        origins = [(0.0, 0.0)]
        shape, geom = gp.build_ellipse_shape((110.0, 220.0), 55.0, 33.0, 0.3, 0, origins)
        blk = geom["curves"]["_0"]
        curves = blk["curves"]
        self.assertEqual(len(curves), 32)
        # 始点と終点が一致
        self.assertAlmostEqual(curves[0]["p0"]["x"], curves[-1]["p3"]["x"], places=9)
        self.assertAlmostEqual(curves[0]["p0"]["y"], curves[-1]["p3"]["y"], places=9)
        # 隣接セグメントが連結
        for i in range(31):
            self.assertAlmostEqual(curves[i]["p3"]["x"], curves[i + 1]["p0"]["x"], places=9)
            self.assertAlmostEqual(curves[i]["p3"]["y"], curves[i + 1]["p0"]["y"], places=9)

    # 10. 画像の premultiply と 2048 縮小
    def test_10_image_premultiply_and_downscale_2048(self):
        # premultiply 単体確認: (200, 100, 50, 128) -> (~100, ~50, ~25, 128)
        premul = gp.premultiply_rgba(bytes([200, 100, 50, 128, 255, 255, 255, 0, 10, 20, 30, 255]))
        self.assertEqual(premul[0:4], bytes([100, 50, 25, 128]))
        self.assertEqual(premul[4:8], bytes([0, 0, 0, 0]))
        self.assertEqual(premul[8:12], bytes([10, 20, 30, 255]))

        # 3000x1500 PNG -> 2048x1024 に縮小 + premultiply
        if gp.HAS_PILLOW or shutil.which("magick") or shutil.which("convert"):
            big_png = _make_test_png(3000, 1500, (200, 100, 50, 128))
            w, h, raw = gp.decode_and_prepare_image(big_png)
            self.assertEqual((w, h), (2048, 1024))
            self.assertEqual(len(raw), w * h * 4)
            # 先頭画素が premultiply 済みであること
            self.assertAlmostEqual(raw[0], 100, delta=2)
            self.assertAlmostEqual(raw[1], 50, delta=2)
            self.assertAlmostEqual(raw[2], 25, delta=2)
            self.assertEqual(raw[3], 128)

    # 11. UUID の決定性
    def test_11_deterministic_uuids(self):
        self.assertEqual(gp.make_note_id("線形代数"), gp.make_note_id("線形代数"))
        self.assertNotEqual(gp.make_note_id("線形代数"), gp.make_note_id("微積分"))
        # ページ UUID は大文字小文字を正規化
        self.assertEqual(gp.make_page_id("ABCD-1234"), gp.make_page_id("abcd-1234"))
        self.assertEqual(gp.make_pdf_id("deadbeef"), gp.make_pdf_id("deadbeef"))
        self.assertEqual(gp.make_image_id("att-1"), gp.make_image_id("att-1"))
        self.assertEqual(gp.make_outline_id("ol-1"), gp.make_outline_id("ol-1"))

    # 12. 検証関数の異常系
    def test_12_validation_error_cases(self):
        base = gp.make_minimal_archive()
        self.assertEqual(gp.validate_archive(base), [])

        # ID 重複 (strokes)
        a = copy.deepcopy(base)
        st = {
            "id": {"rawValue": 1}, "drawOrder": 1, "layerID": 0,
            "style": {"color": "black", "width": 1.0, "opacity": 1.0, "lineStyle": "solid"},
            "inkGeometry": gp.make_dot_geometry((10.0, 10.0), 0.5),
            "revision": 0, "erasedIntervals": [], "isVisible": True,
        }
        a["content"]["strokes"] = [st, copy.deepcopy(st)]
        self.assertTrue(any("duplicate stroke id" in e for e in gp.validate_archive(a)))

        # layer 不在
        a = copy.deepcopy(base)
        st_bad_layer = copy.deepcopy(st)
        st_bad_layer["layerID"] = 99
        a["content"]["strokes"] = [st_bad_layer]
        self.assertTrue(any("layerID" in e for e in gp.validate_archive(a)))

        # width 0
        a = copy.deepcopy(base)
        st_w0 = copy.deepcopy(st)
        st_w0["style"]["width"] = 0.0
        a["content"]["strokes"] = [st_w0]
        self.assertTrue(any("width" in e for e in gp.validate_archive(a)))

        # 設定不一致 (mode._0 != content.pageConfiguration)
        a = copy.deepcopy(base)
        a["mode"]["paged"]["_0"]["orientation"] = "landscape"
        self.assertTrue(any("does not match" in e for e in gp.validate_archive(a)))

        # PDF 参照切れ
        a = copy.deepcopy(base)
        a["content"]["pages"][0]["configuration"]["background"] = {
            "pdf": {"sourceID": "00000000-0000-0000-0000-000000000000", "pageIndex": 0}
        }
        self.assertTrue(any("unknown pdf sourceID" in e for e in gp.validate_archive(a)))

        # 目次循環
        a = copy.deepcopy(base)
        a["outline"] = [
            {"id": "A", "title": "1", "parentID": "B"},
            {"id": "B", "title": "2", "parentID": "A"},
        ]
        self.assertTrue(any("cycle" in e for e in gp.validate_archive(a)))

        # 画像寸法超過 (> 2048)
        a = copy.deepcopy(base)
        st_img = copy.deepcopy(st)
        st_img["image"] = {
            "id": gp.make_image_id("x"),
            "width": 2049,
            "height": 10,
            "bytes": base64.b64encode(b"\x00" * (2049 * 10 * 4)).decode("ascii"),
        }
        a["content"]["strokes"] = [st_img]
        self.assertTrue(any("dimensions out of range" in e for e in gp.validate_archive(a)))

    # 13. NaN を出さない
    def test_13_no_nan_in_output(self):
        a = gp.make_minimal_archive()
        a["content"]["pages"][0]["dimensions"]["width"] = float("nan")
        errs = gp.validate_archive(a)
        self.assertTrue(any("non-finite" in e for e in errs))
        with self.assertRaises(ValueError):
            gp.encode_envelope(a)

    # 14. マーカーが先に出る
    def test_14_highlighter_ordered_first(self):
        src = Path("input/線形代数.goodnotes")
        if not src.exists():
            self.skipTest("input/線形代数.goodnotes not present")
        arch, stats = gp.convert_goodnotes_to_archive(src)
        self.assertGreater(stats["counts"].get("highlighter", 0), 0)
        # ページごとにマーカーの drawOrder が非マーカーより小さいことを確認
        dims = [(p["dimensions"]["width"], p["dimensions"]["height"]) for p in arch["content"]["pages"]]
        origins = gp.page_origins(dims)
        per_page_hl: dict[int, list[int]] = {}
        per_page_other: dict[int, list[int]] = {}
        for st in arch["content"]["strokes"]:
            geom = st["inkGeometry"]
            if "dot" in geom:
                cy = geom["dot"]["center"]["y"]
            else:
                blk = geom["curves"]["_0"]
                oy = blk["localOrigin"]["y"]
                ys = [c[k]["y"] + oy for c in blk["curves"] for k in ("p0", "p1", "p2", "p3")]
                cy = (min(ys) + max(ys)) / 2.0
            # 所属ページを判定
            pidx = min(
                range(len(dims)),
                key=lambda i: abs(cy - (origins[i][1] + dims[i][1] / 2.0)),
            )
            is_hl = st["style"]["opacity"] < 0.99
            if is_hl:
                per_page_hl.setdefault(pidx, []).append(st["drawOrder"])
            else:
                per_page_other.setdefault(pidx, []).append(st["drawOrder"])
        for pidx, hl_orders in per_page_hl.items():
            other_orders = per_page_other.get(pidx, [])
            if other_orders:
                self.assertLess(max(hl_orders), min(other_orders))

    # 15. 共有設定が blank のとき PDF ページと白紙ページが共存できる
    def test_15_shared_blank_allows_mixed_pdf_and_blank_pages(self):
        arch = gp.make_minimal_archive()
        pdf_id = gp.make_pdf_id("dummy")
        arch["pdfAssets"] = [{"id": pdf_id, "name": "test.pdf", "data": base64.b64encode(b"%PDF-1.4").decode("ascii")}]
        pdf_cfg = dict(gp.SHARED_PAGE_CONFIG)
        pdf_cfg["background"] = {"pdf": {"sourceID": pdf_id, "pageIndex": 0}}
        arch["content"]["pages"].append({
            "id": gp.make_page_id("minimal-page-1"),
            "configuration": pdf_cfg,
            "dimensions": {"width": 595.0, "height": 842.0},
        })
        self.assertEqual(gp.validate_archive(arch), [])

    # 追加: 目次循環入力でも出力は循環なしにサニタイズされる
    def test_16_outline_cycle_sanitization(self):
        pages_out = [{"id": gp.make_page_id("p1")}]
        # 循環が混入したノード木でも build_outline は循環なしを返す
        node_a = {"uuid": "u1", "title": "A", "page": "p1", "children": []}
        node_b = {"uuid": "u2", "title": "B", "page": "p1", "children": [node_a]}
        node_a["children"].append(node_b)
        out = gp.build_outline([node_a], pages_out, ["p1"])
        self.assertEqual(len(out), 2)
        arch = gp.make_minimal_archive()
        arch["outline"] = out
        self.assertEqual(gp.validate_archive(arch), [])

    # 追加: 既定の出力ファイル名は UUID (<note_id>.papyrus)
    def test_17_default_output_is_uuid_filename(self):
        parser = gp.build_arg_parser()
        args_default = parser.parse_args(["input/線形代数.goodnotes"])
        self.assertTrue(args_default.uuid_filename)
        args_no_uuid = parser.parse_args(["--no-uuid-filename", "input/線形代数.goodnotes"])
        self.assertFalse(args_no_uuid.uuid_filename)

    # 追加: sRGB→リニア色変換と線幅 6/11 変換
    def test_18_srgb_to_linear_and_width_conversion(self):
        self.assertEqual(gp.srgb_to_linear(0.0), 0.0)
        self.assertEqual(gp.srgb_to_linear(1.0), 1.0)
        # sRGB 0.302 (#4D) -> linear ~0.0742
        self.assertAlmostEqual(gp.srgb_to_linear(0.3019608), 0.07421, places=4)
        src = Path("input/線形代数.goodnotes")
        if src.exists():
            arch, _ = gp.convert_goodnotes_to_archive(src)
            # ペン 1.55906 GN 単位 -> 0.85039 pt (= 0.3 mm)
            pen_strokes = [s for s in arch["content"]["strokes"] if s["style"]["opacity"] >= 0.99]
            self.assertAlmostEqual(pen_strokes[0]["style"]["width"], 1.5590552 * 6.0 / 11.0, places=5)
            # マーカーは半透明 (0.45)
            hl_strokes = [s for s in arch["content"]["strokes"] if s["style"]["opacity"] < 0.99]
            self.assertEqual(len(hl_strokes), 25)
            self.assertAlmostEqual(hl_strokes[0]["style"]["opacity"], 0.45, places=5)


if __name__ == "__main__":
    unittest.main()

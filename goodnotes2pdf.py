#!/usr/bin/env python3
"""goodnotes2pdf.py — GoodNotes 6 (.goodnotes) を PDF に変換する最小コンバータ。

    python3 goodnotes2pdf.py 入力.goodnotes [出力.pdf] [--no-text] [--paper letter|a4|ipad|fit]

.goodnotes の構造 (解析結果の詳細は FORMAT.md)
------------------------------------------------
ZIP コンテナ:

    index.notes.pb   repeated { 1: page_uuid, 2: "notes/<page_uuid>" }  …ページ順
    notes/<uuid>     length-delimited protobuf の並び (1 ページ分)
                     ・要素 = field 7 { 1: uuid, 2: bv41 ブロブ, 4: RGBA, ... }
                     ・最後に field 21 の「ページ末尾レコード」(テキスト要素などを保持)
    search/<uuid>   検索インデックス (テキストの語ごとの矩形、ページの URL など)
    index.events.pb イベントログ (文書名・言語・ページ生成時刻・添付ファイルなど)

bv41 ブロブ = "bv41" + u32 展開後サイズ + u32 圧縮サイズ + LZ4 block

手書きブロブを LZ4 展開すると:
    "tpl\\0" + u32 + 30B テンプレート + 02 00 + f32 線幅
    + u32 n + n x u16(01 00) + 00 00 + f32 x0,y0
    + u32 m + 2m 個の f32 組 … 2 次ベジェ (制御点, 端点)
テキストブロブを LZ4 展開すると protobuf:
    1: { 1: 本文, 2: { 40: f32 フォントサイズ, ... }, 3: {...} }

座標系は 1/96 inch 相当 (Letter なら 816 x 1056)。PDF は 1/72 inch なので
0.75 倍して 612 x 792 pt に載せる。用紙サイズはファイルに保存されていないため
既定は Letter で、はみ出した手書きに合わせてページを少し広げる。

制限
----
* 手書き・テキスト(URL ラベル)のみ。貼り付けた画像/PDF は要素として存在しない
  (attachments/ に実体はあるが、どのページのどこに置かれたかの情報がない)。
* 線幅は要素ごとの一定値 (筆圧による太さ変化は再現しない)。
* 消しゴム等の操作要素は幾何を持たないため出力されない。
"""

import sys
import math
import struct
import zipfile
import zlib

# --------------------------------------------------------------------------
# protobuf (wire format)
# --------------------------------------------------------------------------
def _varint(b, i):
    x = 0
    shift = 0
    while True:
        c = b[i]
        i += 1
        x |= (c & 0x7F) << shift
        if not c & 0x80:
            return x, i
        shift += 7


def pb_fields(b):
    """protobuf メッセージを (field, kind, value) のリストにほどく。"""
    i = 0
    out = []
    while i < len(b):
        try:
            key, i = _varint(b, i)
        except IndexError:
            break
        fn, wt = key >> 3, key & 7
        if fn == 0 or wt in (6, 7):
            break
        if wt == 0:
            v, i = _varint(b, i)
            out.append((fn, 'v', v))
        elif wt == 2:
            n, i = _varint(b, i)
            out.append((fn, 'b', b[i:i + n]))
            i += n
        elif wt == 5:
            out.append((fn, 'f', b[i:i + 4]))
            i += 4
        elif wt == 1:
            out.append((fn, 'd', b[i:i + 8]))
            i += 8
        else:
            out.append((fn, '?', wt))
            break
    return out


def pb_stream(b):
    """length-delimited で連結されたメッセージ列を読む。"""
    i = 0
    out = []
    while i < len(b):
        n, i = _varint(b, i)
        out.append(b[i:i + n])
        i += n
    return out


def pb_str(msg):
    return msg.decode('utf-8', 'replace')


def pb_floats(msg):
    return [struct.unpack('<f', v)[0] for fn, wt, v in pb_fields(msg) if wt == 'f']


# --------------------------------------------------------------------------
# LZ4 block 展開
# --------------------------------------------------------------------------
def lz4_decompress(src):
    out = bytearray()
    i = 0
    n = len(src)
    while i < n:
        token = src[i]
        i += 1
        literal = token >> 4
        if literal == 15:
            while True:
                b = src[i]
                i += 1
                literal += b
                if b != 255:
                    break
        out += src[i:i + literal]
        i += literal
        if i >= n:
            break
        offset = src[i] | (src[i + 1] << 8)
        i += 2
        match = token & 15
        if match == 15:
            while True:
                b = src[i]
                i += 1
                match += b
                if b != 255:
                    break
        match += 4
        start = len(out) - offset
        for k in range(match):
            out.append(out[start + k])
    return bytes(out)


def unpack_bv41(blob):
    """bv41 コンテナ -> 展開後のバイト列 (失敗時 None)"""
    if not blob or blob[:4] != b'bv41':
        return None
    try:
        _total, clen = struct.unpack('<II', blob[4:12])
        return lz4_decompress(blob[12:12 + clen])
    except (struct.error, IndexError):
        return None


# --------------------------------------------------------------------------
# 手書き 1 ストローク分のデコード
# --------------------------------------------------------------------------
TEMPLATE = b'vuA(v)A(S(uu))A(S(uuuu))vA(f)\x00'


def decode_drawing(blob):
    """bv41 ブロブ -> {'width': float, 'pts': [(x, y), ...]} (失敗時 None)

    ペンの種類によってテンプレート文字列が違う（万年筆・筆ペンなどは別形式）が、
    ボールペン系・鉛筆などは同じレイアウトなので、テンプレート文字列は読み飛ばす。
    """
    raw = unpack_bv41(blob)
    if raw is None or raw[:4] != b'tpl\x00':
        return None
    try:
        i = 8
        end = raw.find(b'\x00', i)                 # テンプレート文字列の終端
        if end < 0 or end - i > 200:
            return None
        i = end + 1
        i += 2                                      # 01 00 / 02 00
        width, = struct.unpack('<f', raw[i:i + 4])
        i += 4
        n, = struct.unpack('<I', raw[i:i + 4])
        i += 4
        if n == 0:                                  # 空要素
            return dict(width=0.0, pts=[])
        if n > 200000:
            return None
        i += 2 + 2 * n + 2                          # 0000, n x u16, 0000
        x0, y0 = struct.unpack('<ff', raw[i:i + 8])
        i += 8
        # ペンによっては x0,y0 のあとに追加パラメータ（テクスチャ等）が入るので、
        # 点数として筋の通る位置をいくつか試す。
        for extra in (0, 4, 8, 12, 16, 20, 24):
            p = i + extra
            if p + 4 > len(raw):
                break
            m, = struct.unpack('<I', raw[p:p + 4])
            if not (0 < m <= 200000):
                continue
            end = p + 4 + m * 16
            if end > len(raw) + 2:
                continue
            try:
                pts = [(x0, y0)]
                k = p + 4
                for _ in range(2 * m):
                    x, y = struct.unpack('<ff', raw[k:k + 8])
                    k += 8
                    pts.append((x, y))
            except struct.error:
                continue
            if all(-2000 <= x <= 20000 and -2000 <= y <= 20000 for x, y in pts):
                out = dict(width=width, pts=pts)
                dash = _tail_dash(raw[k:])
                if dash:
                    out['dash'] = dash
                return out
        return None
    except (struct.error, IndexError):
        return None


def _tail_dash(tail):
    """インクの末尾にある破線パターン（u16 1, u32 個数, f32+pad × n）を読む。"""
    if len(tail) < 6 or tail[:2] != b'\x01\x00':
        return None
    try:
        cnt, = struct.unpack('<I', tail[2:6])
    except struct.error:
        return None
    if not (2 <= cnt <= 8) or 6 + cnt * 8 > len(tail) + 1:
        return None
    vals = []
    p = 6
    for _ in range(cnt):
        if p + 8 > len(tail):
            break
        vals.append(struct.unpack('<f', tail[p:p + 4])[0])
        p += 8
    if len(vals) >= 2 and all(0 <= v < 1000 for v in vals):
        return vals
    return None


def decode_variable(blob):
    """可変幅ペン（万年筆・筆ペン・マスキングテープ） -> {'width', 'pts'}

    ペイロードは (x, y, 幅) の 12 バイト組が主だが、点列の間に
    「区切り」や別配列（u16 など）が挟まる。ここでは
    「直前の点から近い (x, y, 幅) だけを繋ぐ」ことで点列を復元する。
    """
    raw = unpack_bv41(blob)
    if raw is None or raw[:4] != b'tpl\x00':
        return None
    end = raw.find(b'\x00', 8)
    if end < 0:
        return None
    best = []
    n = len(raw)
    for start in range(end + 1, min(n - 12, end + 260)):
        try:
            x, y, w = struct.unpack('<fff', raw[start:start + 12])
        except struct.error:
            break
        if not (0 <= x <= 2000 and 0 <= y <= 2000 and 0.05 <= w <= 60):
            continue
        pts = [(x, y, w)]
        k = start + 12
        miss = 0
        while k + 12 <= n:
            nx, ny, nw = struct.unpack('<fff', raw[k:k + 12])
            ok = 0 <= nx <= 2000 and 0 <= ny <= 2000 and 0.05 <= nw <= 60
            if ok and math.hypot(nx - pts[-1][0], ny - pts[-1][1]) < 80:
                pts.append((nx, ny, nw))
                k += 12
                miss = 0
                continue
            k += 2                     # 区切り/別配列を飛ばす
            miss += 1
            if miss > 60:
                break
        if len(pts) > len(best):
            best = pts
    if len(best) < 2:
        return None
    widths = [p[2] for p in best]
    med = sorted(widths)[len(widths) // 2]
    width = med * 2 if med < 5 else med
    return dict(width=width, pts=[(p[0], p[1]) for p in best], widths=widths)


def decode_shape(elem):
    """図形要素（field 9 に頂点列） -> {'width', 'pts', 'closed'} (なければ None)"""
    if 9 not in elem:
        return None
    try:
        s = {fn: v for fn, wt, v in pb_fields(elem[9])}
    except Exception:
        return None
    if 1 not in s:
        return None
    pts = []
    for fn, wt, v in pb_fields(s[1]):
        if fn == 1 and wt == 'b':
            f = pb_floats(v)
            if len(f) >= 2:
                pts.append((f[0], f[1]))
    if not pts:
        return None
    width = 0.0
    if 15 in s:
        f = pb_floats(s[15])
        if f:
            width = f[0]
    return dict(width=width, pts=pts, closed=len(pts) > 2)


def decode_shape_curve(elem):
    """ベジェ曲線（field 9.2 = 始点, 制御点, 終点） -> 3 点。"""
    if 9 not in elem:
        return None
    try:
        s = {fn: v for fn, wt, v in pb_fields(elem[9])}
        if 2 not in s:
            return None
        q = {fn: v for fn, wt, v in pb_fields(s[2])}
        pts = []
        for k in (1, 2, 3):
            if k in q:
                f = pb_floats(q[k])
                if len(f) >= 2:
                    pts.append((f[0], f[1]))
        if len(pts) != 3:
            return None
        width = 0.0
        if 15 in s:
            f = pb_floats(s[15])
            if f:
                width = f[0]
        return dict(width=width, pts=pts, closed=False, curve=True)
    except Exception:
        return None


def decode_shape_ellipse(elem):
    """楕円系の図形（field 9.3 / 9.4 = 中心 + 半径） -> 近似の頂点列。"""
    if 9 not in elem:
        return None
    try:
        s = {fn: v for fn, wt, v in pb_fields(elem[9])}
        key = 4 if 4 in s else None      # 9.3 は別用途（描かない）
        if key is None:
            return None
        q = {fn: v for fn, wt, v in pb_fields(s[key])}
        c = pb_floats(q[1]) if 1 in q else []
        r = pb_floats(q[2]) if 2 in q else []
    except Exception:
        return None
    if len(c) < 2 or len(r) < 2:
        return None
    cx, cy = c[0], c[1]
    rx, ry = abs(r[0]), abs(r[1])
    if rx <= 0 or ry <= 0:
        return None
    width = 0.0
    if 15 in s:
        f = pb_floats(s[15])
        if f:
            width = f[0]
    pts = []
    for k in range(49):
        a = 2 * math.pi * k / 48
        pts.append((cx + rx * math.cos(a), cy + ry * math.sin(a)))
    return dict(width=width, pts=pts, closed=False)


def _smooth_closed(pts, steps=64):
    """5 点で閉じた図形は楕円として描く（GoodNotes の図形ツールと同じ扱い）。"""
    xs = [p[0] for p in pts]
    ys = [p[1] for p in pts]
    cx, cy = (min(xs) + max(xs)) / 2.0, (min(ys) + max(ys)) / 2.0
    rx, ry = (max(xs) - min(xs)) / 2.0, (max(ys) - min(ys)) / 2.0
    out = []
    for k in range(steps + 1):
        a = 2 * math.pi * k / steps
        out.append((cx + rx * math.cos(a), cy + ry * math.sin(a)))
    return out


def jpeg_info(data):
    """JPEG の (幅, 高さ, 成分数) を返す。"""
    i = 2
    n = len(data)
    while i < n - 9:
        if data[i] != 0xFF:
            i += 1
            continue
        marker = data[i + 1]
        if marker in (0xC0, 0xC1, 0xC2, 0xC3, 0xC5, 0xC6, 0xC7,
                      0xC9, 0xCA, 0xCB, 0xCD, 0xCE, 0xCF):
            h = (data[i + 5] << 8) | data[i + 6]
            w = (data[i + 7] << 8) | data[i + 8]
            comps = data[i + 9]
            return w, h, comps
        if marker in (0xD8, 0xD9) or 0xD0 <= marker <= 0xD7:
            i += 2
            continue
        seglen = (data[i + 2] << 8) | data[i + 3]
        i += 2 + seglen
    return None


def decode_text(blob):
    """テキスト要素 -> {'text': str, 'font': float} (失敗時 None)"""
    raw = unpack_bv41(blob)
    if raw is None:
        return None
    try:
        top = {fn: v for fn, wt, v in pb_fields(raw)}
        body = {fn: v for fn, wt, v in pb_fields(top[1])}
        text = pb_str(body[1])
        font = 0.0
        if 2 in body:
            style = {fn: v for fn, wt, v in pb_fields(body[2])}
            if 40 in style:
                font = struct.unpack('<f', style[40])[0]
        return dict(text=text, font=font)
    except (KeyError, struct.error):
        return None


def read_document(path):
    """-> [{'uuid', 'strokes': [(rgb, width, pts)], 'text': {...}|None}]"""
    z = zipfile.ZipFile(path)
    names = set(z.namelist())

    order = []
    if 'index.notes.pb' in names:
        for rec in pb_stream(z.read('index.notes.pb')):
            f = pb_fields(rec)
            if len(f) >= 2 and f[0][1] == 'b' and f[1][1] == 'b':
                order.append((pb_str(f[0][2]), pb_str(f[1][2])))
    if not order:
        order = [(n[len('notes/'):], n) for n in sorted(names) if n.startswith('notes/')]

    try:
        bg_map = read_page_backgrounds(z, names)
    except Exception:
        bg_map = {}
    pages = []
    for puid, key in order:
        strokes = []
        texts = []
        images = []
        if key in names:
            for rec in pb_stream(z.read(key)):
                fields = pb_fields(rec)
                fns = [fn for fn, wt, v in fields]
                if fns and fns[0] == 7:                     # 手書き/図形要素
                    elem = {fn: v for fn, wt, v in pb_fields(fields[0][2])}
                    if 2 not in elem:
                        continue
                    if 14 in elem:              # field 14 = 非表示（削除・隠し要素）
                        continue
                    d = decode_drawing(elem[2])
                    if not d or len(d['pts']) < 2:
                        d = decode_variable(elem[2])    # 可変幅ペン
                    if not d or len(d['pts']) < 2:
                        d = decode_shape(elem)          # 図形（直線・多角形）
                    if not d or len(d['pts']) < 2:
                        d = decode_shape_curve(elem)    # 2 次ベジェ
                    if not d or len(d['pts']) < 2:
                        d = decode_shape_ellipse(elem)  # 楕円・円（近似）
                    if not d or len(d['pts']) < 2:
                        continue
                    if d.get('closed'):
                        d = dict(d, pts=d['pts'] + [d['pts'][0]])
                    color = (0.0, 0.0, 0.0)
                    if 4 in elem:
                        c = pb_floats(elem[4])
                        if len(c) >= 3:
                            color = tuple(c[:3])
                    strokes.append((color, d['width'], d['pts'],
                                    d.get('widths'), d.get('dash')))
                elif fns == [1]:                            # 画像要素（枠 + 添付）
                    try:
                        sub = {fn: v for fn, wt, v in pb_fields(fields[0][2])}
                        if 2 in sub and 4 in sub:
                            origin = pb_floats({fn: v for fn, wt, v in pb_fields(sub[2])}[1])
                            size = pb_floats({fn: v for fn, wt, v in pb_fields(sub[2])}[2])
                            att = pb_str(sub[4])
                            key_att = 'attachments/' + att
                            if key_att in names:
                                data = z.read(key_att)
                                info = jpeg_info(data)
                                if info and len(origin) >= 2 and len(size) >= 2:
                                    images.append(dict(x=origin[0], y=origin[1],
                                                       w=size[0], h=size[1],
                                                       data=data, info=info))
                    except (KeyError, IndexError, struct.error):
                        pass
                elif fns == [21]:                           # ページ末尾レコード
                    page = {fn: v for fn, wt, v in pb_fields(fields[0][2])}
                    pos = None
                    if 20 in page:
                        p20 = {fn: v for fn, wt, v in pb_fields(page[20])}
                        if 1 in p20:
                            v = pb_floats(p20[1])
                            if len(v) >= 2:
                                pos = (v[0], v[1])
                    if 32 in page:
                        box = {fn: v for fn, wt, v in pb_fields(page[32])}
                        if 1 in box:
                            holder = {fn: v for fn, wt, v in pb_fields(box[1])}
                            if 2 in holder:
                                t = decode_text(holder[2])
                                if t:
                                    size = pb_floats(box[2]) if 2 in box else [0, 0]
                                    inset = pb_floats(box[10]) if 10 in box else [10, 10, 10, 10]
                                    texts.append(dict(text=t['text'], font=t['font'],
                                                      w=size[0] if size else 0,
                                                      h=size[1] if len(size) > 1 else 0,
                                                      inset=inset, pos=pos))
        pages.append(dict(uuid=puid, strokes=strokes, texts=texts, text=None, images=images,
                          background=bg_map.get(puid[:-1]) or bg_map.get(puid)))
    return pages


def read_page_backgrounds(z, names):
    """index.events.pb から page_uuid -> 背景 PDF のバイト列 を引く。

    ページレコード(type 54) の field 3.1 = 背景要素の UUID、
    要素レコード(type 2) の field 2 = 要素 UUID / field 4 = 添付 UUID。
    """
    if 'index.events.pb' not in names:
        return {}
    try:
        events = pb_stream(z.read('index.events.pb'))
    except KeyError:
        return {}
    page_elem = {}
    elem_att = {}
    for rec in events:
        fs = pb_fields(rec)
        if len(fs) < 2:
            continue
        kind = fs[1][0]
        body = {fn: v for fn, wt, v in pb_fields(fs[1][2])}
        if kind == 54 and 3 in body:
            sub = {fn: v for fn, wt, v in pb_fields(body[3])}
            if 1 in sub:
                page_elem[pb_str(fs[0][2])] = pb_str(sub[1])
        elif kind == 2 and 2 in body and 4 in body:
            elem_att[pb_str(body[2])] = pb_str(body[4])

    # ページ ID は index.notes.pb 側と末尾 1 文字だけ違う（…436 と …435）ので
    # 最後の 1 文字を落とした形で引く。
    out = {}
    for page_uuid, elem_uuid in page_elem.items():
        att = elem_att.get(elem_uuid)
        if not att:
            continue
        key = 'attachments/' + att
        if key in names:
            out[page_uuid[:-1]] = z.read(key)
    return out


def read_outline(z, names):
    """index.events.pb の type 65 から目次（アウトライン）を読む。"""
    if 'index.events.pb' not in names:
        return []
    items = []
    try:
        events = pb_stream(z.read('index.events.pb'))
    except KeyError:
        return []
    for rec in events:
        fs = pb_fields(rec)
        if len(fs) < 2 or fs[1][0] != 65:
            continue
        m = {fn: v for fn, wt, v in pb_fields(fs[1][2])}
        title = ''
        if 5 in m:
            sub = {fn: v for fn, wt, v in pb_fields(m[5])}
            if 1 in sub:
                title = pb_str(sub[1])
        parent = None
        if 6 in m:
            sub = {fn: v for fn, wt, v in pb_fields(m[6])}
            if 1 in sub:
                parent = pb_str(sub[1])
        items.append(dict(uuid=pb_str(m[1]) + pb_str(m[2]) if 2 in m else pb_str(m[1]),
                          title=title,
                          page=pb_str(m[1]),
                          parent=parent,
                          ts=m.get(10, 0)))
    # uuid は field 1 = ページ UUID なので、項目固有の ID は field 2 を使う
    for rec, it in zip([r for r in events if pb_fields(r) and len(pb_fields(r)) > 1
                        and pb_fields(r)[1][0] == 65], items):
        m = {fn: v for fn, wt, v in pb_fields(pb_fields(rec)[1][2])}
        it['uuid'] = pb_str(m[2]) if 2 in m else it['uuid']
    # 同じ項目が複数回出てくる（移動など）ので、最後のものを残す
    latest = {}
    for it in items:
        prev = latest.get(it['uuid'])
        if prev is None or (it.get('ts') or 0) >= (prev.get('ts') or 0):
            latest[it['uuid']] = it
    items = sorted(latest.values(), key=lambda x: (x.get('ts') or 0))
    # 親子関係
    by_uuid = {it['uuid']: it for it in items}
    for it in items:
        it['children'] = []
    roots = []
    for it in items:
        parent = by_uuid.get(it['parent']) if it['parent'] else None
        if parent is not None and parent is not it:
            parent['children'].append(it)
        else:
            roots.append(it)
    return roots


def is_highlighter(rgb):
    return rgb[0] > 0.8 and rgb[1] > 0.6 and rgb[2] < 0.4


# Helvetica の文字幅 (AFM, 1/1000 em) — テキストの版面合わせ用
HELV = {' ': 278, '!': 278, '"': 355, '#': 556, '$': 556, '%': 889, '&': 667,
        "'": 191, '(': 333, ')': 333, '*': 389, '+': 584, ',': 278, '-': 333,
        '.': 278, '/': 278, ':': 278, ';': 278, '<': 584, '=': 584, '>': 584,
        '?': 556, '@': 1015, '[': 278, '\\': 278, ']': 278, '^': 469, '_': 556,
        '`': 333, '{': 334, '|': 260, '}': 334, '~': 584}
for _c in '0123456789':
    HELV[_c] = 556
for _c, _w in zip('ABCDEFGHIJKLMNOPQRSTUVWXYZ',
                  [667, 667, 722, 722, 667, 611, 778, 722, 278, 500, 667, 556, 833,
                   722, 778, 667, 778, 722, 667, 611, 722, 667, 944, 667, 667, 611]):
    HELV[_c] = _w
for _c, _w in zip('abcdefghijklmnopqrstuvwxyz',
                  [556, 556, 500, 556, 556, 278, 556, 556, 222, 222, 500, 222, 833,
                   556, 556, 556, 556, 333, 500, 278, 556, 500, 722, 500, 500, 500]):
    HELV[_c] = _w


def text_width(s, font):
    return sum(HELV.get(c, 556) for c in s) / 1000.0 * font


def pdf_escape(s):
    return s.replace('\\', r'\\').replace('(', r'\(').replace(')', r'\)')


# --------------------------------------------------------------------------
# 最小 PDF ライタ
# --------------------------------------------------------------------------
class PdfSource:
    """別の PDF（GoodNotes の書き出し）からページの中身を借りるための最小リーダ。"""

    def __init__(self, path):
        import re
        self.b = path if isinstance(path, (bytes, bytearray)) else open(path, 'rb').read()
        xs = int(re.search(rb'startxref\s+(\d+)', self.b[-4096:]).group(1))
        hdr = re.match(rb'xref\s+0 (\d+)\s+', self.b[xs:])
        n = int(hdr.group(1))
        pos = xs + hdr.end()
        self.offsets = [0] * n
        for k in range(n):
            line = self.b[pos:pos + 20]
            pos += 20
            if k:
                self.offsets[k] = int(line[:10])
        self._re = re

    def obj(self, num):
        off = self.offsets[num] if num < len(self.offsets) else 0
        if not off:
            return b''
        end = self.b.find(b'endobj', off)
        return self.b[off:end]

    def stream(self, num):
        o = self.obj(num)
        m = self._re.search(rb'stream\r?\n', o)
        if not m:
            return b''
        data = o[m.end():]
        data = data[:data.rfind(b'endstream')]
        if b'/FlateDecode' in o[:m.start()]:
            return zlib.decompress(data)
        return data

    def pages(self):
        """ページオブジェクト番号を表示順で返す。"""
        rex = self._re
        root = None
        for n in range(1, len(self.offsets)):
            o = self.obj(n)
            if b'/Type /Catalog' in o:
                m = rex.search(rb'/Pages\s+(\d+)\s+0\s+R', o)
                if m:
                    root = int(m.group(1))
                    break
        out = []

        def walk(num):
            d = self.obj(num)
            kids = rex.search(rb'/Kids\s*\[([^\]]*)\]', d)
            if kids:
                for k in rex.findall(rb'(\d+)\s+0\s+R', kids.group(1)):
                    walk(int(k))
            else:
                out.append(num)

        if root is not None:
            walk(root)
        return out

    @staticmethod
    def _balanced(data, i):
        """i が指す '<<' から対応する '>>' までを返す。"""
        depth = 0
        j = i
        while j < len(data):
            if data[j:j + 2] == b'<<':
                depth += 1
                j += 2
            elif data[j:j + 2] == b'>>':
                depth -= 1
                j += 2
                if depth == 0:
                    return data[i:j]
            else:
                j += 1
        return data[i:]

    def page_parts(self, num):
        """-> (content 番号のリスト, resources 参照番号 or None, resources 辞書 or None, MediaBox)"""
        rex = self._re
        d = self.obj(num)
        c = rex.search(rb'/Contents\s*(\[[^\]]*\]|\d+\s+0\s+R)', d)
        contents = []
        if c:
            contents = [int(x) for x in rex.findall(rb'(\d+)\s+0\s+R', c.group(1))]
        res = res_inline = None
        r = rex.search(rb'/Resources\s+(\d+)\s+0\s+R', d)
        if r:
            res = int(r.group(1))
        else:
            r = rex.search(rb'/Resources\s*(<<)', d)
            if r:
                res_inline = self._balanced(d, r.start(1))
        mb = rex.search(rb'/MediaBox\s*\[([^\]]*)\]', d)
        box = [float(v) for v in rex.findall(rb'-?\d+\.?\d*', mb.group(1))] if mb else None
        return contents, res, res_inline, box


class PDF:
    def __init__(self):
        self.objs = [None]          # 1 始まり
        self.info = None

    def add(self, data):
        self.objs.append(data)
        return len(self.objs) - 1

    def reserve(self):
        self.objs.append(None)
        return len(self.objs) - 1

    def set(self, num, data):
        self.objs[num] = data

    # ---- 別 PDF からのオブジェクト取り込み ----
    def import_from(self, src, num, memo=None):
        if memo is None:
            memo = self._import_memo if hasattr(self, '_import_memo') else {}
            self._import_memo = memo
        if num in memo:
            return memo[num]
        new = self.reserve()
        memo[num] = new
        raw = src.obj(num)
        raw = src._re.sub(rb'^\d+\s+0\s+obj\s*', b'', raw)   # 先頭の "N 0 obj" を落とす
        m = src._re.search(rb'stream\r?\n', raw)
        if m:
            head = raw[:m.start()]
            body = raw[m.end():]
            data = body[:body.rfind(b'endstream')]
            head = self._rewrite_refs(src, head, memo)
            head = src._re.sub(rb'/Length\s+\d+', b'/Length %d' % len(data), head)
            self.set(new, head.rstrip(b'\n') + b'\nstream\n' + data + b'\nendstream')
        else:
            self.set(new, self._rewrite_refs(src, raw, memo))
        return new

    def _rewrite_refs(self, src, data, memo):
        def repl(m):
            return b'%d 0 R' % self.import_from(src, int(m.group(1)), memo)
        return src._re.sub(rb'(\d+)\s+0\s+R', repl, data)

    def write(self, path):
        out = bytearray(b'%PDF-1.4\n%\xe2\xe3\xcf\xd3\n')
        offsets = [0] * len(self.objs)
        for num in range(1, len(self.objs)):
            offsets[num] = len(out)
            out += b'%d 0 obj\n' % num
            out += self.objs[num]
            out += b'\nendobj\n'
        xref = len(out)
        n = len(self.objs)
        out += b'xref\n0 %d\n' % n
        out += b'0000000000 65535 f \n'
        for num in range(1, n):
            out += b'%010d 00000 n \n' % offsets[num]
        info = (b' /Info %d 0 R' % self.info) if self.info else b''
        out += b'trailer\n<< /Size %d /Root 1 0 R' % n + info
        out += b' >>\nstartxref\n%d\n%%%%EOF\n' % xref
        with open(path, 'wb') as f:
            f.write(out)


# 実測: 入稿 PDF のページは 455.04 x 588.45 pt、座標系は 834.24 x 1078.825 単位。
# 変換係数は 455.04 / 834.24 = 6/11 = 0.5454545…（縦も一致）。
PAGE_W_PT, PAGE_H_PT = 455.04, 588.45
PAGE_W_UNIT, PAGE_H_UNIT = 834.24, 1078.825
SCALE = PAGE_W_PT / PAGE_W_UNIT
# name -> (PDF の幅, PDF の高さ, 座標系の幅, 座標系の高さ)
PAPERS = {
    'native': (PAGE_W_PT, PAGE_H_PT, PAGE_W_UNIT, PAGE_H_UNIT),
    'letter': (612.0, 792.0, 816.0, 1056.0),
    'a4':     (595.28, 841.89, 793.7, 1122.5),
    'ipad':   (768.0, 1024.0, 768.0, 1024.0),
}


def content_box(pages, paper, margin=0.0, expand=True):
    """用紙の箱を決める。はみ出した手書きは切り捨てず、箱を広げる。

    -> (src_w, src_h, ox, oy)  座標から (ox, oy) を引いてから使う。
    """
    xs = [p[0] for pg in pages for st in pg['strokes'] for p in st[2]]
    ys = [p[1] for pg in pages for st in pg['strokes'] for p in st[2]]
    if paper == 'fit':
        if not xs:
            return PAGE_W_UNIT, PAGE_H_UNIT, 0.0, 0.0
        ox, oy = min(xs) - margin, min(ys) - margin
        return (max(xs) - ox) + margin, (max(ys) - oy) + margin, ox, oy
    _pw, _ph, src_w, src_h = PAPERS[paper]
    if not expand:
        return src_w, src_h, 0.0, 0.0
    mx = max(xs + [0.0])
    my = max(ys + [0.0])
    return max(src_w, mx + margin), max(src_h, my + margin), 0.0, 0.0


def detect_page_size(pages):
    """背景 PDF（表紙・本文）の MediaBox から用紙サイズ (pt) を推定する。"""
    counts = {}
    for pg in pages:
        blob = pg.get('background')
        if not blob:
            continue
        try:
            s = PdfSource(blob)
            num = s.pages()[0]
            _c, _r, _ri, box = s.page_parts(num)
            if box:
                key = (round(box[2], 2), round(box[3], 2))
                counts[key] = counts.get(key, 0) + 1
        except Exception:
            continue
    if not counts:
        return None
    return max(counts.items(), key=lambda kv: kv[1])[0]


def build_pdf(pages, out_path, paper='native', title=None, with_text=True, background=None,
              use_embedded=True, outline=None, width_scale=1.0):
    has_bg = bool(background) or (use_embedded and any(pg.get('background') for pg in pages))
    bg_size = detect_page_size(pages) if (use_embedded and not background) else None
    if paper == 'native' and bg_size:
        # 背景 PDF の MediaBox を用紙サイズにする（A4 のノートなら A4 になる）
        page_w, page_h = bg_size
        src_w, src_h = page_w * 11.0 / 6.0, page_h * 11.0 / 6.0
        ox = oy = 0.0
        sx = sy = 6.0 / 11.0
    else:
        src_w, src_h, ox, oy = content_box(pages, paper, expand=not has_bg)
        pw, ph, pw_u, ph_u = PAPERS[paper]
        sx = pw / pw_u
        sy = ph / ph_u
        page_w, page_h = src_w * sx, src_h * sy

    pdf = PDF()
    cat = pdf.reserve()
    pages_obj = pdf.reserve()
    pdf.info = pdf.reserve()
    gs = pdf.add(b'<< /Type /ExtGState /ca 0.45 /CA 0.45 >>')
    font = pdf.add(b'<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica '
                   b'/Encoding /WinAnsiEncoding >>')

    def P(p):
        return '%.2f %.2f' % ((p[0] - ox) * sx, page_h - (p[1] - oy) * sy)

    bg = PdfSource(background) if background else None
    bg_pages = bg.pages() if bg else []
    if bg and len(bg_pages) != len(pages):
        raise SystemExit('背景 PDF のページ数 (%d) が .goodnotes (%d) と一致しません'
                         % (len(bg_pages), len(pages)))
    form_cache = {}

    def background_form(pg, index):
        """そのページの背景（埋め込み PDF または --background の該当ページ）を Form XObject に。"""
        if bg:
            key = ('file', index)
            make = lambda: (bg, bg_pages[index])
        elif use_embedded and pg.get('background'):
            key = ('emb', id(pg['background']))
            make = lambda: (PdfSource(pg['background']), None)
        else:
            return None
        if key in form_cache:
            return form_cache[key]
        source, page_obj = make()
        if page_obj is None:
            page_obj = source.pages()[0]
        contents, res, res_inline, _box = source.page_parts(page_obj)
        data = b'\n'.join(source.stream(c) for c in contents)
        d = b'<< /Type /XObject /Subtype /Form /FormType 1 /BBox [0 0 %.2f %.2f]' % (page_w, page_h)
        if res:
            d += b' /Resources %d 0 R' % pdf.import_from(source, res)
        elif res_inline:
            d += b' /Resources ' + pdf._rewrite_refs(source, res_inline, {})
        d += b' /Length %d >>\nstream\n' % len(data) + data + b'\nendstream'
        num = pdf.add(d)
        form_cache[key] = num
        return num

    kids = []
    for page_index, pg in enumerate(pages):
        buf = []
        bg_xobj = background_form(pg, page_index)
        if bg_xobj:
            buf.append('q /FmBg Do Q')
        xobj_entries = []
        if bg_xobj:
            xobj_entries.append(b'/FmBg %d 0 R' % bg_xobj)
        for im in pg.get('images') or []:
            iw, ih, comps = im['info']
            cs = b'/DeviceRGB' if comps >= 3 else b'/DeviceGray'
            num = pdf.add(b'<< /Type /XObject /Subtype /Image /Width %d /Height %d '
                          b'/ColorSpace %s /BitsPerComponent 8 /Filter /DCTDecode /Length %d >>\nstream\n'
                          % (iw, ih, cs, len(im['data'])) + im['data'] + b'\nendstream')
            name = 'Im%d' % len(xobj_entries)
            xobj_entries.append(b'/%s %d 0 R' % (name.encode(), num))
            buf.append('q %.2f 0 0 %.2f %.2f %.2f cm /%s Do Q'
                       % (im['w'] * sx, im['h'] * sy,
                          (im['x'] - ox) * sx,
                          page_h - (im['y'] + im['h'] - oy) * sy,
                          name))
        for want_hl in (True, False):          # マーカーを先に (インクの下)
            for stroke in pg['strokes']:
                rgb, width, pts = stroke[0], stroke[1], stroke[2]
                widths = stroke[3] if len(stroke) > 3 else None
                dash = stroke[4] if len(stroke) > 4 else None
                hl = is_highlighter(rgb)
                if hl != want_hl:
                    continue
                if widths and len(widths) == len(pts) and len(pts) > 2:
                    widths = [x * width_scale for x in widths]
                    # 可変幅: 中心線 + 幅から輪郭を作って塗る
                    left, right = [], []
                    for i, (x, y) in enumerate(pts):
                        if i == 0:
                            dx, dy = pts[1][0] - x, pts[1][1] - y
                        elif i == len(pts) - 1:
                            dx, dy = x - pts[i - 1][0], y - pts[i - 1][1]
                        else:
                            dx, dy = pts[i + 1][0] - pts[i - 1][0], pts[i + 1][1] - pts[i - 1][1]
                        L = math.hypot(dx, dy) or 1.0
                        nx, ny = -dy / L, dx / L
                        # 三つ組の 3 番目: 細いペンは半径相当、テープ系は実幅
                        r = max(widths[i] if widths[i] < 5 else widths[i] / 2.0, 0.2)
                        left.append((x + nx * r, y + ny * r))
                        right.append((x - nx * r, y - ny * r))
                    poly = left + right[::-1]
                    buf.append('q %.3f %.3f %.3f rg' % rgb)
                    buf.append('%s m' % P(poly[0]))
                    for q in poly[1:]:
                        buf.append('%s l' % P(q))
                    buf.append('h f Q')
                    continue
                w = max(width, 0.5)
                buf.append('q')
                if hl:
                    buf.append('/GS%d gs' % gs)
                if dash:
                    # 破線パターンは pt で保存されている（拡大縮小しない）
                    buf.append('[%s] 0 d' % ' '.join('%.2f' % v for v in dash))
                buf.append('%.3f %.3f %.3f RG' % rgb)
                buf.append('%.2f w 1 J 1 j' % (w * width_scale))
                buf.append('%s m' % P(pts[0]))
                i = 1
                while i + 1 < len(pts):        # 2 次ベジェ -> 3 次ベジェ
                    p0, c, e = pts[i - 1], pts[i], pts[i + 1]
                    c1 = (p0[0] + 2.0 / 3.0 * (c[0] - p0[0]),
                          p0[1] + 2.0 / 3.0 * (c[1] - p0[1]))
                    c2 = (e[0] + 2.0 / 3.0 * (c[0] - e[0]),
                          e[1] + 2.0 / 3.0 * (c[1] - e[1]))
                    buf.append('%s %s %s c' % (P(c1), P(c2), P(e)))
                    i += 2
                if i < len(pts):
                    buf.append('%s l' % P(pts[i]))
                buf.append('S')
                if dash:
                    buf.append('[] 0 d')
                buf.append('Q')

        annots = []
        page_texts = pg.get('texts') or ([pg['text']] if pg.get('text') else [])
        for t in (page_texts if with_text else []):
            if not (t and t['text']):
                continue
            font_size = t['font']
            if not (0.5 <= font_size <= 200):
                font_size = (t['h'] or 19.5) * 0.82
            ins = t['inset'] or [10, 10, 10, 10]
            il = ins[0] if len(ins) > 0 else 10.0
            it = ins[1] if len(ins) > 1 else 10.0
            ir = ins[2] if len(ins) > 2 else il
            ib = ins[3] if len(ins) > 3 else it
            pos = t.get('pos')
            px, py = (pos if pos else (0.0, 0.0))
            x0, y0 = px + il, py + it
            if px > src_w or py > src_h:
                continue
            box_h = t['h'] or 19.5
            baseline = y0 + box_h * 0.78
            shown = t['text'].encode('latin-1', 'replace').decode('latin-1')
            buf.append('q 0.15 0.15 0.15 rg BT /F%d %.2f Tf %.2f %.2f Td (%s) Tj ET Q'
                       % (font, font_size * sx, (x0 - ox) * sx,
                          page_h - (baseline - oy) * sy, pdf_escape(shown)))
            if t['w'] and t['h']:
                annots.append(b'<< /Type /Annot /Subtype /Link /Rect [%.2f %.2f %.2f %.2f] '
                              b'/Border [0 0 0] /A << /S /URI /URI (%s) >> >>'
                              % ((px - ox) * sx, page_h - (py + t['h'] + it + ib - oy) * sy,
                                 (px + t['w'] + il + ir - ox) * sx, page_h - (py - oy) * sy,
                                 pdf_escape(t['text'].encode('latin-1', 'replace').decode('latin-1')).encode('latin-1')))

        content = zlib.compress('\n'.join(buf).encode('latin-1'), 9)
        cid = pdf.add(b'<< /Length %d /Filter /FlateDecode >>\nstream\n' % len(content)
                      + content + b'\nendstream')
        annot = b''
        if annots:
            aid = pdf.add(b'[' + b' '.join(annots) + b']')
            annot = b' /Annots %d 0 R' % aid
        pid = pdf.add(
            b'<< /Type /Page /Parent %d 0 R /MediaBox [0 0 %.2f %.2f] /Contents %d 0 R'
            b' /Resources << /ExtGState << /GS%d %d 0 R >> /Font << /F%d %d 0 R >>%s >>%s >>'
            % (pages_obj, page_w, page_h, cid, gs, gs, font, font,
               (b' /XObject << ' + b' '.join(xobj_entries) + b' >>') if xobj_entries else b'',
               annot))
        kids.append(pid)

    pdf.set(pages_obj, b'<< /Type /Pages /Count %d /Kids [%s] >>'
             % (len(kids), b' '.join(b'%d 0 R' % k for k in kids)))

    def pdfstr(s):
        return b'<FEFF' + (s or '').encode('utf-16-be').hex().encode() + b'>'

    outlines_ref = b''
    if outline:
        page_map = {}
        for pg, kid in zip(pages, kids):
            page_map[pg['uuid']] = kid
            page_map[pg['uuid'][:-1]] = kid
        root_num = pdf.reserve()

        def emit(items, parent_num):
            nums = [pdf.reserve() for _ in items]
            total = 0
            for i, (it, num) in enumerate(zip(items, nums)):
                e = b'<< /Title ' + pdfstr(it['title'])
                e += b' /Parent %d 0 R' % parent_num
                dest = page_map.get(it['page']) or page_map.get(it['page'][:-1]) or kids[0]
                e += b' /Dest [%d 0 R /XYZ 0 %.2f 0]' % (dest, page_h)
                if i > 0:
                    e += b' /Prev %d 0 R' % nums[i - 1]
                if i < len(nums) - 1:
                    e += b' /Next %d 0 R' % nums[i + 1]
                kids_ = it.get('children') or []
                if kids_:
                    f, l, c = emit(kids_, num)
                    e += b' /First %d 0 R /Last %d 0 R /Count %d' % (f, l, c)
                    total += c
                e += b' >>'
                pdf.set(num, e)
                total += 1
            return nums[0], nums[-1], total

        first, last, count = emit(outline, root_num)
        pdf.set(root_num, b'<< /Type /Outlines /First %d 0 R /Last %d 0 R /Count %d >>'
                 % (first, last, count))
        outlines_ref = b' /Outlines %d 0 R' % root_num

    pdf.set(cat, b'<< /Type /Catalog /Pages %d 0 R' % pages_obj + outlines_ref + b' >>')
    pdf.set(pdf.info, b'<< /Producer (goodnotes2pdf) /Title %s >>' % pdfstr(title))
    pdf.write(out_path)
    return page_w, page_h


def main(argv):
    args = [a for a in argv[1:] if not a.startswith('--')]
    if not args:
        print('usage: goodnotes2pdf.py in.goodnotes [out.pdf] [--a4|--ipad|--fit|--letter] [--no-text]',
              file=sys.stderr)
        return 2
    src = args[0]
    dst = args[1] if len(args) > 1 else src.rsplit('.', 1)[0] + '.pdf'
    paper = 'native'
    for name in ('a4', 'ipad', 'fit', 'letter'):
        if '--' + name in argv:
            paper = name
    background = None
    if '--background' in argv:
        background = argv[argv.index('--background') + 1]
    pages = read_document(src)
    try:
        _z = zipfile.ZipFile(src)
        outline = read_outline(_z, set(_z.namelist()))
    except Exception:
        outline = []
    wscale = 1.0
    if '--width-scale' in argv:
        wscale = float(argv[argv.index('--width-scale') + 1])
    w, h = build_pdf(pages, dst, paper=paper,
                     title=src.rsplit('/', 1)[-1].rsplit('.', 1)[0],
                     with_text='--no-text' not in argv, background=background,
                     use_embedded='--no-background' not in argv, outline=outline,
                     width_scale=wscale)
    inked = sum(1 for p in pages if p['strokes'])
    texts = sum(1 for p in pages if p.get('texts'))
    bookmarks = ''
    if outline:
        n = sum(1 for _ in [0])
        def count(items):
            return sum(1 + count(it.get('children') or []) for it in items)
        bookmarks = ', 目次 %d 項目' % count(outline)
    print('%s: %d ページ (%d ページに手書き, %d ページに URL ラベル%s) -> %s  [%.0fx%.0f pt]'
          % (src, len(pages), inked, texts, bookmarks, dst, w, h))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))

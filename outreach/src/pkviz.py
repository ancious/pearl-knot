"""pkviz -- tiny dependency-free raster toolkit used to build the outreach GIFs.

Contents
  Canvas            RGB float canvas with anti-aliased primitives
  stroke font       vector (monoline) font, drawn with AA round-capped strokes
  write_png         PNG writer (zlib, stdlib only) for previews
  write_gif         animated GIF89a writer (global median-cut palette, LZW,
                    NETSCAPE looping, per-frame delay, changed-rectangle frames)

Only the Python standard library is used.
"""
import math
import struct
import zlib

# ----------------------------------------------------------------------------
# Canvas
# ----------------------------------------------------------------------------


def clamp01(v):
    return 0.0 if v < 0.0 else (1.0 if v > 1.0 else v)


class Canvas:
    def __init__(self, w, h, bg=(255, 255, 255)):
        self.w, self.h = w, h
        n = w * h
        self.r = [float(bg[0])] * n
        self.g = [float(bg[1])] * n
        self.b = [float(bg[2])] * n

    def copy(self):
        c = Canvas.__new__(Canvas)
        c.w, c.h = self.w, self.h
        c.r, c.g, c.b = self.r[:], self.g[:], self.b[:]
        return c

    # -- basic blending ------------------------------------------------------
    def blend(self, i, col, a):
        ia = 1.0 - a
        self.r[i] = self.r[i] * ia + col[0] * a
        self.g[i] = self.g[i] * ia + col[1] * a
        self.b[i] = self.b[i] * ia + col[2] * a

    def blend_cov(self, cov, col, alpha=1.0):
        """cov: dict {pixel index: coverage in [0,1]}"""
        for i, c in cov.items():
            a = c * alpha
            if a > 0.0:
                self.blend(i, col, a)

    def fill_rect(self, x0, y0, x1, y1, col, alpha=1.0):
        x0, y0 = max(0, int(x0)), max(0, int(y0))
        x1, y1 = min(self.w, int(x1)), min(self.h, int(y1))
        for y in range(y0, y1):
            base = y * self.w
            for x in range(x0, x1):
                self.blend(base + x, col, alpha)

    def vgradient(self, y0, y1, c0, c1):
        for y in range(max(0, y0), min(self.h, y1)):
            t = (y - y0) / max(1, (y1 - y0 - 1))
            col = [c0[k] + (c1[k] - c0[k]) * t for k in range(3)]
            base = y * self.w
            for x in range(self.w):
                i = base + x
                self.r[i], self.g[i], self.b[i] = col

    # -- coverage generators ---------------------------------------------------
    def cov_capsules(self, segs, hw, cov=None):
        """Union (max) coverage of round-capped segments of half-width hw (px).
        segs: list of ((x0,y0),(x1,y1)) in pixel coords (pixel centers at +0.5)."""
        if cov is None:
            cov = {}
        W, H = self.w, self.h
        for (x0, y0), (x1, y1) in segs:
            dx, dy = x1 - x0, y1 - y0
            L2 = dx * dx + dy * dy
            bx0 = max(0, int(math.floor(min(x0, x1) - hw - 1)))
            bx1 = min(W - 1, int(math.ceil(max(x0, x1) + hw + 1)))
            by0 = max(0, int(math.floor(min(y0, y1) - hw - 1)))
            by1 = min(H - 1, int(math.ceil(max(y0, y1) + hw + 1)))
            for py in range(by0, by1 + 1):
                cy = py + 0.5
                base = py * W
                for px in range(bx0, bx1 + 1):
                    cx = px + 0.5
                    if L2 > 1e-12:
                        t = ((cx - x0) * dx + (cy - y0) * dy) / L2
                        t = 0.0 if t < 0.0 else (1.0 if t > 1.0 else t)
                        ex, ey = cx - (x0 + t * dx), cy - (y0 + t * dy)
                    else:
                        ex, ey = cx - x0, cy - y0
                    d = math.sqrt(ex * ex + ey * ey)
                    c = hw - d + 0.5
                    if c <= 0.0:
                        continue
                    if c > 1.0:
                        c = 1.0
                    i = base + px
                    if cov.get(i, 0.0) < c:
                        cov[i] = c
        return cov

    def cov_disk(self, cx, cy, rad, cov=None):
        if cov is None:
            cov = {}
        W, H = self.w, self.h
        for py in range(max(0, int(cy - rad - 1)), min(H, int(cy + rad + 2))):
            base = py * W
            yy = py + 0.5 - cy
            for px in range(max(0, int(cx - rad - 1)), min(W, int(cx + rad + 2))):
                xx = px + 0.5 - cx
                c = rad - math.sqrt(xx * xx + yy * yy) + 0.5
                if c <= 0.0:
                    continue
                if c > 1.0:
                    c = 1.0
                i = base + px
                if cov.get(i, 0.0) < c:
                    cov[i] = c
        return cov

    def cov_polygon(self, pts, cov=None, ss=3):
        """Filled polygon (even-odd), supersampled ss x ss."""
        if cov is None:
            cov = {}
        xs = [p[0] for p in pts]
        ys = [p[1] for p in pts]
        n = len(pts)
        W, H = self.w, self.h
        inc = 1.0 / (ss * ss)
        for py in range(max(0, int(min(ys)) - 1), min(H, int(max(ys)) + 2)):
            for sy in range(ss):
                y = py + (sy + 0.5) / ss
                xints = []
                for k in range(n):
                    (ax, ay), (bx, by) = pts[k], pts[(k + 1) % n]
                    if (ay <= y < by) or (by <= y < ay):
                        xints.append(ax + (y - ay) * (bx - ax) / (by - ay))
                xints.sort()
                for k in range(0, len(xints) - 1, 2):
                    xa, xb = xints[k], xints[k + 1]
                    for px in range(max(0, int(xa) - 1), min(W, int(xb) + 2)):
                        cnt = 0
                        for sx in range(ss):
                            x = px + (sx + 0.5) / ss
                            if xa <= x < xb:
                                cnt += 1
                        if cnt:
                            i = py * W + px
                            cov[i] = min(1.0, cov.get(i, 0.0) + cnt * inc)
        return cov

    # -- convenience -------------------------------------------------------------
    def line(self, pts, width, col, alpha=1.0, closed=False):
        segs = [(pts[k], pts[k + 1]) for k in range(len(pts) - 1)]
        if closed:
            segs.append((pts[-1], pts[0]))
        self.blend_cov(self.cov_capsules(segs, width / 2.0), col, alpha)

    def dashed(self, p0, p1, width, col, dash=8.0, gap=6.0, alpha=1.0):
        L = math.dist(p0, p1)
        if L < 1e-9:
            return
        ux, uy = (p1[0] - p0[0]) / L, (p1[1] - p0[1]) / L
        segs = []
        s = 0.0
        while s < L:
            e = min(L, s + dash)
            segs.append(((p0[0] + ux * s, p0[1] + uy * s), (p0[0] + ux * e, p0[1] + uy * e)))
            s = e + gap
        self.blend_cov(self.cov_capsules(segs, width / 2.0), col, alpha)

    def disk(self, cx, cy, rad, col, alpha=1.0):
        self.blend_cov(self.cov_disk(cx, cy, rad), col, alpha)

    def ring(self, cx, cy, rad, width, col, alpha=1.0, n=72):
        pts = [(cx + rad * math.cos(2 * math.pi * k / n), cy + rad * math.sin(2 * math.pi * k / n)) for k in range(n)]
        self.line(pts, width, col, alpha, closed=True)

    def polygon(self, pts, col, alpha=1.0):
        self.blend_cov(self.cov_polygon(pts), col, alpha)

    def shaded_ball(self, cx, cy, rad, base, alpha_center=1.0, alpha_rim=1.0,
                    light=(-0.45, 0.62, 0.64), ambient=0.30, spec=0.42, shin=34.0,
                    rim_dark=0.22, outline=None):
        """Orthographic shaded sphere of pixel radius rad, painted with alpha.
        Normal n = (dx, dy, nz) with dy pointing UP on screen."""
        Lx, Ly, Lz = light
        ln = math.sqrt(Lx * Lx + Ly * Ly + Lz * Lz)
        Lx, Ly, Lz = Lx / ln, Ly / ln, Lz / ln
        Hx, Hy, Hz = Lx, Ly, Lz + 1.0
        hn = math.sqrt(Hx * Hx + Hy * Hy + Hz * Hz)
        Hx, Hy, Hz = Hx / hn, Hy / hn, Hz / hn
        W, H = self.w, self.h
        inv = 1.0 / rad
        R, G, B = self.r, self.g, self.b
        for py in range(max(0, int(cy - rad - 1)), min(H, int(cy + rad + 2))):
            dy = -(py + 0.5 - cy) * inv
            base_i = py * W
            for px in range(max(0, int(cx - rad - 1)), min(W, int(cx + rad + 2))):
                dx = (px + 0.5 - cx) * inv
                d2 = dx * dx + dy * dy
                dd = math.sqrt(d2)
                cov = (1.0 - dd) * rad + 0.5
                if cov <= 0.0:
                    continue
                if cov > 1.0:
                    cov = 1.0
                nz = math.sqrt(1.0 - d2) if d2 < 1.0 else 0.0
                ndl = dx * Lx + dy * Ly + nz * Lz
                diff = (ndl + 0.35) / 1.35
                if diff < 0.0:
                    diff = 0.0
                ndh = dx * Hx + dy * Hy + nz * Hz
                sp = spec * (ndh ** shin) if ndh > 0.0 else 0.0
                fres = (1.0 - nz) ** 2
                shade = (ambient + (1.0 - ambient) * diff) * (1.0 - rim_dark * fres)
                cr = base[0] * shade + 255.0 * sp
                cg = base[1] * shade + 255.0 * sp
                cb = base[2] * shade + 255.0 * sp
                if outline is not None and dd > 1.0 - 1.6 * inv:
                    # thin darker contour for silhouette legibility
                    t = clamp01((dd - (1.0 - 1.6 * inv)) * rad / 1.6)
                    cr += (outline[0] - cr) * t * 0.6
                    cg += (outline[1] - cg) * t * 0.6
                    cb += (outline[2] - cb) * t * 0.6
                a = (alpha_center + (alpha_rim - alpha_center) * fres) * cov
                i = base_i + px
                ia = 1.0 - a
                R[i] = R[i] * ia + (cr if cr < 255.0 else 255.0) * a
                G[i] = G[i] * ia + (cg if cg < 255.0 else 255.0) * a
                B[i] = B[i] * ia + (cb if cb < 255.0 else 255.0) * a

    # -- text ------------------------------------------------------------------------
    def text(self, x, y_base, s, size, col, weight=0.11, align="left", alpha=1.0, spacing=1.0):
        """size = cap height in px. weight = stroke width / cap height."""
        segs, width = text_segments(s, size, spacing)
        if align == "center":
            x -= width / 2.0
        elif align == "right":
            x -= width
        segs = [((x + a[0], y_base - a[1]), (x + b[0], y_base - b[1])) for a, b in segs]
        cov = self.cov_capsules(segs, max(0.6, weight * size / 2.0))
        self.blend_cov(cov, col, alpha)
        return width


# ----------------------------------------------------------------------------
# Monoline vector font (cap height 6 units, x-height 4, descender -2)
# ----------------------------------------------------------------------------


def _arc(cx, cy, rx, ry, a0, a1, step=10.0):
    n = max(2, int(abs(a1 - a0) / step) + 1)
    return [(cx + rx * math.cos(math.radians(a0 + (a1 - a0) * k / (n - 1))),
             cy + ry * math.sin(math.radians(a0 + (a1 - a0) * k / (n - 1)))) for k in range(n)]


def _ell(cx, cy, rx, ry):
    return _arc(cx, cy, rx, ry, 0, 360)


def _dot(x, y):
    return [(x, y), (x, y)]


def _mirror(strokes, w):
    return [[(w - x, y) for x, y in s] for s in strokes]


_G = {}
_G["A"] = [[(0, 0), (2.1, 6), (4.2, 0)], [(0.75, 2.1), (3.45, 2.1)]]
_G["B"] = [[(0, 3)] + [(0, 0), (0, 6), (2.4, 6)] + _arc(2.4, 4.5, 1.5, 1.5, 90, -90) + [(0, 3)],
           [(2.4, 3)] + _arc(2.6, 1.5, 1.6, 1.5, 90, -90) + [(0, 0)]]
_G["C"] = [_arc(2.3, 3, 2.3, 3, 50, 310)]
_G["D"] = [[(1.6, 0), (0, 0), (0, 6), (1.6, 6)] + _arc(1.6, 3, 2.5, 3, 90, -90)]
_G["E"] = [[(3.8, 6), (0, 6), (0, 0), (3.8, 0)], [(0, 3.1), (3.2, 3.1)]]
_G["F"] = [[(3.8, 6), (0, 6), (0, 0)], [(0, 3.1), (3.2, 3.1)]]
_G["G"] = [_arc(2.3, 3, 2.3, 3, 50, 360) + [(4.6, 0.6)], [(4.6, 2.8), (2.6, 2.8)]]
_G["H"] = [[(0, 0), (0, 6)], [(4, 0), (4, 6)], [(0, 3.1), (4, 3.1)]]
_G["I"] = [[(0, 0), (0, 6)]]
_G["J"] = [[(3, 6), (3, 1.6)] + _arc(1.5, 1.6, 1.5, 1.6, 0, -180)]
_G["K"] = [[(0, 0), (0, 6)], [(4, 6), (0, 2.0)], [(1.35, 3.35), (4.1, 0)]]
_G["L"] = [[(0, 6), (0, 0), (3.6, 0)]]
_G["M"] = [[(0, 0), (0, 6), (2.5, 1.2), (5, 6), (5, 0)]]
_G["N"] = [[(0, 0), (0, 6), (4.2, 0), (4.2, 6)]]
_G["O"] = [_ell(2.5, 3, 2.5, 3)]
_G["P"] = [[(0, 0), (0, 6), (2.5, 6)] + _arc(2.5, 4.4, 1.6, 1.6, 90, -90) + [(0, 2.8)]]
_G["Q"] = [_ell(2.5, 3, 2.5, 3), [(3.0, 1.3), (5.0, -0.5)]]
_G["R"] = [[(0, 0), (0, 6), (2.5, 6)] + _arc(2.5, 4.4, 1.6, 1.6, 90, -90) + [(0, 2.8)], [(2.1, 2.8), (4.1, 0)]]
_G["S"] = [_arc(2.0, 4.5, 1.9, 1.5, 25, 270) + _arc(2.0, 1.5, 2.1, 1.5, 90, -155)]
_G["T"] = [[(0, 6), (4.4, 6)], [(2.2, 6), (2.2, 0)]]
_G["U"] = [[(0, 6), (0, 2.1)] + _arc(2.1, 2.1, 2.1, 2.1, 180, 360) + [(4.2, 6)]]
_G["V"] = [[(0, 6), (2.1, 0), (4.2, 6)]]
_G["W"] = [[(0, 6), (1.4, 0), (2.8, 4.6), (4.2, 0), (5.6, 6)]]
_G["X"] = [[(0, 0), (4, 6)], [(0, 6), (4, 0)]]
_G["Y"] = [[(0, 6), (2.1, 3), (4.2, 6)], [(2.1, 3), (2.1, 0)]]
_G["Z"] = [[(0, 6), (4, 6), (0, 0), (4, 0)]]

_G["a"] = [_ell(1.8, 2, 1.8, 2), [(3.6, 4), (3.6, 0)]]
_G["b"] = [[(0, 6), (0, 0)], _ell(1.8, 2, 1.8, 2)]
_G["c"] = [_arc(1.85, 2, 1.85, 2, 45, 315)]
_G["d"] = [_ell(1.8, 2, 1.8, 2), [(3.6, 6), (3.6, 0)]]
_G["e"] = [[(0.05, 2.0), (3.6, 2.0)] + _arc(1.8, 2, 1.8, 2, 0, 318)]
_G["f"] = [_arc(2.3, 5.0, 1.0, 1.0, 30, 180) + [(1.3, 0)], [(0.1, 4), (2.5, 4)]]
_G["g"] = [_ell(1.8, 2, 1.8, 2), [(3.6, 4), (3.6, -0.4)] + _arc(1.8, -0.4, 1.8, 1.6, 0, -160)]
_G["h"] = [[(0, 6), (0, 0)], [(0, 2.3)] + _arc(1.7, 2.3, 1.7, 1.7, 180, 0) + [(3.4, 0)]]
_G["i"] = [[(0, 0), (0, 4)], _dot(0, 5.6)]
_G["j"] = [[(1.2, 4), (1.2, -1.0)] + _arc(0.2, -1.0, 1.0, 1.0, 0, -150), _dot(1.2, 5.6)]
_G["k"] = [[(0, 6), (0, 0)], [(3.1, 4), (0, 1.3)], [(1.15, 2.3), (3.3, 0)]]
_G["l"] = [[(0, 6), (0, 0.9)] + _arc(0.9, 0.9, 0.9, 0.9, 180, 270)]
_G["m"] = [[(0, 0), (0, 4)], [(0, 2.8)] + _arc(1.3, 2.8, 1.3, 1.2, 180, 0) + [(2.6, 0)],
           [(2.6, 2.8)] + _arc(3.9, 2.8, 1.3, 1.2, 180, 0) + [(5.2, 0)]]
_G["n"] = [[(0, 0), (0, 4)], [(0, 2.3)] + _arc(1.7, 2.3, 1.7, 1.7, 180, 0) + [(3.4, 0)]]
_G["o"] = [_ell(1.9, 2, 1.9, 2)]
_G["p"] = [[(0, 4), (0, -2)], _ell(1.8, 2, 1.8, 2)]
_G["q"] = [_ell(1.8, 2, 1.8, 2), [(3.6, 4), (3.6, -2)]]
_G["r"] = [[(0, 0), (0, 4)], [(0, 2.2)] + _arc(1.9, 2.0, 1.9, 2.0, 174, 70)]
_G["s"] = [_arc(1.6, 3.0, 1.5, 1.0, 25, 270) + _arc(1.6, 1.0, 1.7, 1.0, 90, -155)]
_G["t"] = [[(1.0, 5.4), (1.0, 0.8)] + _arc(1.8, 0.8, 0.8, 0.8, 180, 270) + [(2.4, 0)], [(0, 4), (2.4, 4)]]
_G["u"] = [[(0, 4), (0, 1.7)] + _arc(1.7, 1.7, 1.7, 1.7, 180, 360), [(3.4, 4), (3.4, 0)]]
_G["v"] = [[(0, 4), (1.7, 0), (3.4, 4)]]
_G["w"] = [[(0, 4), (1.15, 0), (2.3, 3.2), (3.45, 0), (4.6, 4)]]
_G["x"] = [[(0, 0), (3.2, 4)], [(0, 4), (3.2, 0)]]
_G["y"] = [[(0, 4), (1.75, 0)], [(3.4, 4), (1.1, -2)]]
_G["z"] = [[(0, 4), (3.2, 4), (0, 0), (3.2, 0)]]

_G["0"] = [_ell(2.0, 3, 2.0, 3)]
_G["1"] = [[(0.3, 4.8), (1.8, 6), (1.8, 0)]]
_G["2"] = [_arc(2.0, 4.2, 1.9, 1.8, 160, -30) + [(0, 0), (4.0, 0)]]
_G["3"] = [_arc(1.9, 4.55, 1.8, 1.45, 150, -90) + _arc(1.9, 1.55, 2.0, 1.55, 90, -150)]
_G["4"] = [[(3.0, 0), (3.0, 6), (0, 1.8), (4.1, 1.8)]]
_G["5"] = [[(3.6, 6), (0.5, 6), (0.25, 3.3)] + _arc(1.9, 2.0, 2.0, 2.0, 140, -150)]
_G["6"] = [_ell(2.0, 1.95, 2.0, 1.95), _arc(3.4, 1.95, 3.4, 4.0, 180, 105)]
_G["7"] = [[(0, 6), (4, 6), (1.4, 0)]]
_G["8"] = [_ell(2.0, 4.55, 1.65, 1.45), _ell(2.0, 1.55, 2.0, 1.55)]
_G["9"] = [_ell(2.0, 4.05, 2.0, 1.95), _arc(0.6, 4.05, 3.4, 4.0, 0, -75)]

_G["."] = [_dot(0, 0.15)]
_G[","] = [[(0.4, 0.4), (-0.3, -1.2)]]
_G[":"] = [_dot(0, 0.15), _dot(0, 3.6)]
_G[";"] = [[(0.4, 0.4), (-0.3, -1.2)], _dot(0.4, 3.6)]
_G["("] = [_arc(2.6, 2.3, 2.3, 4.2, 118, 242)]
_G[")"] = _mirror(_G["("], 3.0)
_G["-"] = [[(0, 2.5), (2.2, 2.5)]]
_G["−"] = [[(0, 2.8), (3.4, 2.8)]]  # minus
_G["–"] = [[(0, 2.6), (3.4, 2.6)]]  # en dash
_G["="] = [[(0, 1.9), (3.4, 1.9)], [(0, 3.7), (3.4, 3.7)]]
_G["<"] = [[(3.4, 5.0), (0, 2.8), (3.4, 0.6)]]
_G[">"] = _mirror(_G["<"], 3.4)
_G["≤"] = [[(3.4, 5.8), (0, 3.9), (3.4, 2.0)], [(0, 0.5), (3.4, 0.5)]]  # <=
_G["≥"] = _mirror(_G["≤"], 3.4)
_G["→"] = [[(0, 2.8), (5.0, 2.8)], [(3.4, 4.3), (5.0, 2.8), (3.4, 1.3)]]  # ->
_G["/"] = [[(0, -0.6), (3.0, 6.4)]]
_G["+"] = [[(0, 2.8), (3.4, 2.8)], [(1.7, 1.1), (1.7, 4.5)]]
_G["·"] = [_dot(0, 2.8)]
_G["'"] = [[(0, 6), (0, 4.4)]]
_G["’"] = [[(0.4, 6), (0, 4.4)]]
_G["!"] = [[(0, 6), (0, 1.9)], _dot(0, 0.15)]
_G["?"] = [_arc(1.8, 4.3, 1.8, 1.7, 160, -60) + [(1.8, 1.9)], _dot(1.8, 0.15)]
_G["|"] = [[(0, -1.5), (0, 6.5)]]
_G["≠"] = [[(0, 1.9), (3.4, 1.9)], [(0, 3.7), (3.4, 3.7)], [(0.8, 0.2), (2.6, 5.4)]]

_SPACE = 2.4
_TRACK = 1.35


def _glyph(ch):
    st = _G.get(ch)
    if st is None:
        st = _G["?"]
    xs = [p[0] for s in st for p in s]
    x0, x1 = min(xs), max(xs)
    return [[(x - x0, y) for x, y in s] for s in st], x1 - x0


def text_segments(s, size, spacing=1.0):
    k = size / 6.0
    x = 0.0
    segs = []
    first = True
    for ch in s:
        if ch == " ":
            x += _SPACE * k * spacing
            continue
        st, w = _glyph(ch)
        if not first:
            x += _TRACK * k * spacing
        first = False
        for stroke in st:
            pts = [(x + px * k, py * k) for px, py in stroke]
            for a in range(len(pts) - 1):
                segs.append((pts[a], pts[a + 1]))
        x += w * k
    return segs, x


def text_width(s, size, spacing=1.0):
    return text_segments(s, size, spacing)[1]


# ----------------------------------------------------------------------------
# Output: PNG preview
# ----------------------------------------------------------------------------


def _to8(v):
    v = int(v + 0.5)
    return 0 if v < 0 else (255 if v > 255 else v)


def write_png(path, cv):
    raw = bytearray()
    for y in range(cv.h):
        raw.append(0)
        base = y * cv.w
        for x in range(cv.w):
            i = base + x
            raw += bytes((_to8(cv.r[i]), _to8(cv.g[i]), _to8(cv.b[i])))

    def chunk(t, data):
        c = struct.pack(">I", len(data)) + t + data
        return c + struct.pack(">I", zlib.crc32(t + data) & 0xFFFFFFFF)

    png = b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", cv.w, cv.h, 8, 2, 0, 0, 0))
    png += chunk(b"IDAT", zlib.compress(bytes(raw), 9)) + chunk(b"IEND", b"")
    with open(path, "wb") as f:
        f.write(png)


# ----------------------------------------------------------------------------
# Output: animated GIF
# ----------------------------------------------------------------------------


def _key6(r, g, b):
    return (_to8(r) >> 2) << 12 | (_to8(g) >> 2) << 6 | (_to8(b) >> 2)


def median_cut(hist, ncolors):
    """hist: dict key6 -> count. Returns list of (r,g,b) 8-bit colors."""
    items = [((k >> 12) & 63, (k >> 6) & 63, k & 63, c) for k, c in hist.items()]
    boxes = [items]
    while len(boxes) < ncolors:
        # split the box with largest (range * population^0.5)
        best, bi, bax = -1, -1, 0
        for idx, bx in enumerate(boxes):
            if len(bx) < 2:
                continue
            rng = [max(p[a] for p in bx) - min(p[a] for p in bx) for a in range(3)]
            ax = rng.index(max(rng))
            pop = sum(p[3] for p in bx)
            score = rng[ax] * math.sqrt(pop)
            if score > best:
                best, bi, bax = score, idx, ax
        if bi < 0 or best <= 0:
            break
        bx = sorted(boxes[bi], key=lambda p: p[bax])
        tot = sum(p[3] for p in bx)
        acc, cut = 0, 1
        for j, p in enumerate(bx):
            acc += p[3]
            if acc >= tot / 2:
                cut = max(1, min(len(bx) - 1, j + 1))
                break
        boxes[bi:bi + 1] = [bx[:cut], bx[cut:]]
    pal = []
    for bx in boxes:
        tot = sum(p[3] for p in bx)
        pal.append(tuple(int(round(sum(p[a] * p[3] for p in bx) / tot * 255 / 63)) for a in range(3)))
    return pal


def _lzw(indices, min_size=8):
    """GIF LZW (variable code size, clear at 4096). Follows the omggif encoder logic."""
    clear = 1 << min_size
    eoi = clear + 1
    out = bytearray()
    cur, nbits = 0, 0
    code_size = min_size + 1
    next_code = eoi + 1
    table = {}

    def emit(code):
        nonlocal cur, nbits
        cur |= code << nbits
        nbits += code_size
        while nbits >= 8:
            out.append(cur & 0xFF)
            cur >>= 8
            nbits -= 8

    emit(clear)
    it = iter(indices)
    prefix = next(it)
    for k in it:
        key = (prefix << 8) | k
        v = table.get(key)
        if v is not None:
            prefix = v
            continue
        emit(prefix)
        if next_code == 4096:
            emit(clear)
            next_code = eoi + 1
            code_size = min_size + 1
            table = {}
        else:
            if next_code >= (1 << code_size):
                code_size += 1
            table[key] = next_code
            next_code += 1
        prefix = k
    emit(prefix)
    emit(eoi)
    if nbits > 0:
        out.append(cur & 0xFF)
    return bytes(out)


def write_gif(path, frames, delays_cs, ncolors=256, sample_every=1):
    """frames: list of Canvas (same size). delays_cs: per-frame delay in 1/100 s.
    Global median-cut palette; each frame stored as the bounding rectangle of
    pixels whose palette index changed (disposal = 1, no transparency)."""
    W, H = frames[0].w, frames[0].h
    hist = {}
    for fi, cv in enumerate(frames):
        if fi % sample_every:
            continue
        for i in range(0, W * H, 2):
            k = _key6(cv.r[i], cv.g[i], cv.b[i])
            hist[k] = hist.get(k, 0) + 1
    pal = median_cut(hist, ncolors)
    while len(pal) < 256:
        pal.append((0, 0, 0))
    lut = {}

    def nearest(k):
        r, g, b = ((k >> 12) & 63) * 255 / 63, ((k >> 6) & 63) * 255 / 63, (k & 63) * 255 / 63
        best, bi = 1e18, 0
        for j, (pr, pg, pb) in enumerate(pal[:ncolors]):
            d = (pr - r) ** 2 * 0.30 + (pg - g) ** 2 * 0.59 + (pb - b) ** 2 * 0.11
            if d < best:
                best, bi = d, j
        return bi

    out = bytearray(b"GIF89a")
    out += struct.pack("<HHBBB", W, H, 0xF7, 0, 0)  # global color table, 8 bits
    for c in pal:
        out += bytes(c)
    out += b"\x21\xFF\x0BNETSCAPE2.0\x03\x01\x00\x00\x00"  # loop forever
    prev = None
    for fi, cv in enumerate(frames):
        idx = bytearray(W * H)
        for i in range(W * H):
            k = _key6(cv.r[i], cv.g[i], cv.b[i])
            v = lut.get(k)
            if v is None:
                v = nearest(k)
                lut[k] = v
            idx[i] = v
        if prev is None:
            x0, y0, x1, y1 = 0, 0, W - 1, H - 1
        else:
            x0, y0, x1, y1 = W, H, -1, -1
            for y in range(H):
                row = slice(y * W, (y + 1) * W)
                a, b = idx[row], prev[row]
                if a != b:
                    y0 = min(y0, y)
                    y1 = y
                    xs = [x for x in range(W) if a[x] != b[x]]
                    x0 = min(x0, xs[0])
                    x1 = max(x1, xs[-1])
            if x1 < 0:  # identical frame: 1x1 patch
                x0 = y0 = x1 = y1 = 0
        sub = bytearray()
        for y in range(y0, y1 + 1):
            sub += idx[y * W + x0: y * W + x1 + 1]
        d = int(delays_cs[fi])
        out += b"\x21\xF9\x04" + struct.pack("<BHBB", 0x04, d, 0, 0)
        out += b"\x2C" + struct.pack("<HHHHB", x0, y0, x1 - x0 + 1, y1 - y0 + 1, 0)
        out.append(8)
        data = _lzw(sub, 8)
        for p in range(0, len(data), 255):
            blk = data[p:p + 255]
            out.append(len(blk))
            out += blk
        out.append(0)
        prev = idx
    out.append(0x3B)
    with open(path, "wb") as f:
        f.write(out)
    return len(out)


# ----------------------------------------------------------------------------
# Independent GIF reader (for verification only)
# ----------------------------------------------------------------------------


def read_gif_info(path):
    """Minimal standalone GIF parser + LZW decoder. Returns dict with size,
    frame count, delays, loop flag, and the fully composited LAST frame as
    palette indices (to cross-check against the encoder input)."""
    data = open(path, "rb").read()
    assert data[:6] in (b"GIF89a", b"GIF87a"), "bad signature"
    W, H, flags, bgi, _ = struct.unpack("<HHBBB", data[6:13])
    p = 13
    gct = None
    if flags & 0x80:
        n = 2 << (flags & 7)
        gct = data[p:p + 3 * n]
        p += 3 * n
    frames, delays, loop = 0, [], False
    screen = bytearray(W * H)
    delay = 0
    while True:
        b = data[p]
        p += 1
        if b == 0x3B:
            break
        if b == 0x21:
            label = data[p]
            p += 1
            blocks = []
            while data[p]:
                blocks.append(data[p + 1:p + 1 + data[p]])
                p += 1 + data[p]
            p += 1
            if label == 0xF9:
                delay = struct.unpack("<H", blocks[0][1:3])[0]
            if label == 0xFF and blocks and blocks[0][:11] == b"NETSCAPE2.0":
                loop = True
            continue
        if b == 0x2C:
            x0, y0, w, h, f2 = struct.unpack("<HHHHB", data[p:p + 9])
            p += 9
            assert not (f2 & 0x80) and not (f2 & 0x40)
            mcs = data[p]
            p += 1
            raw = bytearray()
            while data[p]:
                raw += data[p + 1:p + 1 + data[p]]
                p += 1 + data[p]
            p += 1
            pix = _lzw_decode(raw, mcs, w * h)
            assert len(pix) == w * h, "decoded %d px, expected %d" % (len(pix), w * h)
            for yy in range(h):
                screen[(y0 + yy) * W + x0:(y0 + yy) * W + x0 + w] = pix[yy * w:(yy + 1) * w]
            frames += 1
            delays.append(delay)
            continue
        raise ValueError("unexpected block 0x%02x at %d" % (b, p - 1))
    return {"size": (W, H), "n_frames": frames, "delays_cs": delays, "loop": loop,
            "last_frame": screen, "palette": gct}


def _lzw_decode(raw, mcs, npix):
    clear = 1 << mcs
    eoi = clear + 1
    pos = 0  # bit position
    out = bytearray()
    size = mcs + 1
    tab = None
    prev = None
    nbits_total = len(raw) * 8

    def reset():
        return [bytes([i]) for i in range(clear)] + [b"", b""]

    tab = reset()
    while pos + size <= nbits_total:
        byte_i = pos >> 3
        chunk = int.from_bytes(raw[byte_i:byte_i + 3], "little")
        code = (chunk >> (pos & 7)) & ((1 << size) - 1)
        pos += size
        if code == clear:
            tab = reset()
            size = mcs + 1
            prev = None
            continue
        if code == eoi:
            break
        if code < len(tab):
            entry = tab[code]
            if prev is not None:
                tab.append(prev + entry[:1])
        else:
            entry = prev + prev[:1]
            tab.append(entry)
        out += entry
        prev = entry
        if len(tab) >= (1 << size) and size < 12:
            size += 1
    return out

"""Render the rotating Maehara-Oshiro trefoil: outreach/visuals/trefoil15_rotate.gif

Exact Maehara-Oshiro 15-pearl trefoil (coordinates read verbatim from
pearl15_coords.json), 15 balls of diameter 1, orthographic camera tilted
ELEV degrees above the xy-plane, rotating 360 deg about the vertical z-axis.

Rendering is exact for this scene: balls are pairwise interior-disjoint and of
equal radius, so painting them far-to-near by center depth gives the correct
visibility (orthographic). Each unit string edge lies inside the union of its
two end balls; the half-edge inside ball i is painted immediately before ball
i, which is also exact. Balls are semi-transparent (more opaque at the rim) so
the string polygon through the centers can be seen.

Usage: python3 -I make_trefoil_gif.py input/pearl15_coords.json outreach/visuals [--preview DIR]
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pkviz as pv  # noqa: E402

src, outdir = sys.argv[1], sys.argv[2]
preview = sys.argv[sys.argv.index("--preview") + 1] if "--preview" in sys.argv else None
quick = "--quick" in sys.argv

D = json.load(open(src))
P = [tuple(p) for p in D["points"]]
N = len(P)
assert N == 15
CROSS = D["under_over_crossings_zproj"]
LABELS = "ABC"

W, H = 600, 600
STRIP = 92                 # caption strip height (px)
VIEW_H = H - STRIP
NFR = 90 if not quick else 6
DELAY = 9                  # 1/100 s  -> 8.1 s loop
ELEV = math.radians(38.0)  # camera elevation above the xy-plane
BG0, BG1 = (248, 247, 244), (233, 231, 226)
PEARL = (236, 230, 218)
STRING = (46, 50, 58)
ACCENT = (52, 84, 122)
INK = (30, 32, 36)
INK2 = (92, 94, 98)

cz = sum(p[2] for p in P) / N  # rotate about the vertical axis through the centroid


def cam(p, th):
    """world -> (X right, Y up, depth toward viewer)"""
    c, s = math.cos(th), math.sin(th)
    x = c * p[0] - s * p[1]
    y = s * p[0] + c * p[1]
    z = p[2] - cz
    ce, se = math.cos(ELEV), math.sin(ELEV)
    return (x, y * se + z * ce, -y * ce + z * se)


# fit: max extent over all angles (+ ball radius 0.5 + label headroom)
ext_x = ext_y = 0.0
for k in range(72):
    th = 2 * math.pi * k / 72
    for p in P:
        X, Y, _ = cam(p, th)
        ext_x = max(ext_x, abs(X) + 0.5)
        ext_y = max(ext_y, abs(Y) + 0.5)
SCALE = min((W - 40) / (2 * ext_x), (VIEW_H - 40) / (2 * ext_y))
RAD = 0.5 * SCALE
OX, OY = W / 2.0, VIEW_H / 2.0 + 6


def scr(X, Y):
    return (OX + X * SCALE, OY - Y * SCALE)


def lerp3(a, b, t):
    return tuple(a[k] + (b[k] - a[k]) * t for k in range(3))


def crossing_points(c):
    u, o = c["under"], c["over"]
    pu = lerp3(P[u], P[(u + 1) % N], c["s_under"])
    po = lerp3(P[o], P[(o + 1) % N], c["t_over"])
    return pu, po


static = pv.Canvas(W, H, BG0)
static.vgradient(0, VIEW_H, BG0, BG1)
static.fill_rect(0, VIEW_H, W, H, (252, 251, 249))
static.fill_rect(0, VIEW_H, W, VIEW_H + 1, (200, 198, 192))
static.text(W / 2, VIEW_H + 38, "p(trefoil) ≤ 15 pearls (Maehara–Oshiro 1999)", 18.5, INK,
            weight=0.12, align="center")
static.text(W / 2, VIEW_H + 66,
            "exact coordinates · 15 tangent unit balls · string = polygon through centers",
            11.5, INK2, weight=0.12, align="center")
static.text(W / 2, VIEW_H + 84, "A, B, C mark the three crossings seen from directly above",
            11.5, INK2, weight=0.12, align="center")


def render(th, xray):
    """xray in [0,1]: 0 = opaque pearls, 1 = translucent pearls with visible string."""
    cv = static.copy()
    C = [cam(p, th) for p in P]
    S = [scr(c[0], c[1]) for c in C]
    order = sorted(range(N), key=lambda i: C[i][2])  # far -> near (exact for disjoint equal balls)
    hw = max(1.6, 0.022 * SCALE)
    a_c = 1.0 - 0.58 * xray
    a_r = 1.0 - 0.06 * xray
    for i in order:
        if xray > 0.0:
            # half-edges inside ball i (centre -> tangency point with each neighbour)
            segs = []
            for j in ((i - 1) % N, (i + 1) % N):
                m = ((S[i][0] + S[j][0]) / 2, (S[i][1] + S[j][1]) / 2)
                segs.append((S[i], m))
            cv.blend_cov(cv.cov_capsules(segs, hw), STRING, 1.0)
        cv.shaded_ball(S[i][0], S[i][1], RAD, PEARL, alpha_center=a_c, alpha_rim=a_r,
                       ambient=0.38, spec=0.30, shin=22.0, rim_dark=0.30, outline=(112, 109, 102))
    # crossing markers (overlay): dashed vertical from under-strand point to
    # over-strand point (they share x,y), continued up to a lettered badge.
    for c, lab in zip(CROSS, LABELS):
        pu, po = crossing_points(c)
        a = scr(*cam(pu, th)[:2])
        b = scr(*cam(po, th)[:2])
        top = scr(*cam((po[0], po[1], po[2] + 0.62), th)[:2])
        cv.dashed(a, b, 2.0, ACCENT, dash=5, gap=4, alpha=0.95)
        cv.disk(a[0], a[1], 3.2, ACCENT)
        cv.disk(b[0], b[1], 3.2, ACCENT)
        cv.line([b, top], 1.4, ACCENT, 0.9)
        cv.disk(top[0], top[1], 11.5, (252, 251, 249), 0.96)
        cv.ring(top[0], top[1], 11.5, 1.6, ACCENT)
        cv.text(top[0], top[1] + 6.0, lab, 12, ACCENT, weight=0.15, align="center")
    tag = "pearls" if xray < 0.5 else "x-ray: string visible"
    cv.text(W - 16, 26, tag, 11.5, INK2, weight=0.12, align="right")
    return cv


def xray_weight(f):
    """opaque for the first half turn, translucent for the second, smooth fades."""
    u = f / NFR
    def ss(a, b, x):
        t = min(1.0, max(0.0, (x - a) / (b - a)))
        return t * t * (3 - 2 * t)
    return ss(0.40, 0.52, u) * (1.0 - ss(0.90, 1.0, u))


frames = []
for f in range(NFR):
    th = 2 * math.pi * f / NFR
    frames.append(render(th, xray_weight(f)))
    if preview and f in (0, NFR // 6, NFR // 3, NFR // 2, 2 * NFR // 3):
        pv.write_png(os.path.join(preview, "trefoil_f%02d.png" % f), frames[-1])
    print("frame", f, file=sys.stderr) if f % 15 == 0 else None

os.makedirs(outdir, exist_ok=True)
path = os.path.join(outdir, "trefoil15_rotate.gif")
nbytes = pv.write_gif(path, frames, [DELAY] * NFR, sample_every=6)
print("wrote", path, nbytes, "bytes;", NFR, "frames;", NFR * DELAY / 100.0, "s; scale %.1f px/unit" % SCALE)

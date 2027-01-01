"""Schematic animation: why twelve pearls cannot knot.

Storyboard:
  1. A knotted 6-vertex core polygon: every ear triangle (v[i-1], v[i], v[i+1])
     must be pierced by the string (an unpierced ear can be cut off by a
     triangle move, leaving 5 sticks; every 5-stick polygon is unknotted).
     The core drawn is a REAL 6-stick trefoil (found by find_hexcore.py:
     alternating 3-crossing diagram, Gauss code 1-2-3-1-2-3), and the pierce
     points shown are the computed segment/triangle intersection points.
  2. Two disjoint ears that must cross each other: four tangency flashes and a
     short unit chord. Drawn as an exact planar unit-disk configuration
     (all distances shown as tangencies are exactly 1, no overlaps); the
     closing of ear 1 is a schematic motion, not a simulation.
  3. The unit chord shortcuts the necklace: fewer pearls, still knotted ->
     contradiction with minimality. The knotted part is drawn as a labelled
     box (standard knot-theory convention) -- no fake knotted 12-pearl
     configuration is drawn, because none exists.
  End card: '<= 12 pearls: no knot possible (new theorem)'.

Usage: python3 -I make_why12_gif.py OUTDIR [--preview DIR]
"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pkviz as pv  # noqa: E402
import find_hexcore as hx  # noqa: E402  (module prints its search summary on import)

outdir = sys.argv[1]
preview = sys.argv[sys.argv.index("--preview") + 1] if "--preview" in sys.argv else None

W, H = 600, 600
HEAD = 66
CAP_Y = 482
BG = (248, 247, 244)
INK = (30, 32, 36)
INK2 = (96, 98, 102)
STRING = (46, 50, 58)
ACCENT = (52, 84, 122)
FILL = (120, 124, 130)
PEARL = (236, 230, 218)
OUTL = (112, 109, 102)
STAGE_C = (W / 2, (HEAD + CAP_Y) / 2 + 4)


def pearl(cv, x, y, r, alpha=1.0):
    cv.shaded_ball(x, y, r, PEARL, alpha_center=alpha, alpha_rim=alpha, ambient=0.38, spec=0.30,
                   shin=22.0, rim_dark=0.30, outline=OUTL)


def base(step, title, lines):
    cv = pv.Canvas(W, H, BG)
    cv.text(24, 38, "Why 12 pearls cannot knot", 19, INK, weight=0.14)
    cv.text(W - 24, 32, "SCHEMATIC · not to scale", 10, INK2, weight=0.13, align="right", spacing=1.1)
    # step indicator
    for k in range(3):
        x = W - 24 - (2 - k) * 22 - 4
        if k + 1 == step:
            cv.disk(x, 54, 5.0, ACCENT)
        else:
            cv.ring(x, 54, 4.5, 1.3, INK2, 0.8)
    cv.fill_rect(24, HEAD, W - 24, HEAD + 1, (210, 208, 202))
    cv.fill_rect(24, CAP_Y, W - 24, CAP_Y + 1, (210, 208, 202))
    if title:
        cv.disk(37, CAP_Y + 28, 12, ACCENT)
        cv.text(37, CAP_Y + 34, str(step), 12, (250, 250, 250), weight=0.16, align="center")
        cv.text(58, CAP_Y + 34, title, 15, INK, weight=0.13)
        for k, ln in enumerate(lines):
            cv.text(58, CAP_Y + 60 + 21 * k, ln, 12, INK2, weight=0.12)
    return cv


# ---------------------------------------------------------------- scene 1
V3 = hx.make(-50, 1.4, 0.6)
X1 = hx.crossings(V3)
EARS = hx.ears_pierced(V3)
assert len(X1) == 3 and hx.alternating(V3, X1) and all(EARS)
xs = [v[0] for v in V3]
ys = [v[1] for v in V3]
S1_SCALE = 150.0
S1_OFF = ((max(xs) + min(xs)) / 2, (max(ys) + min(ys)) / 2)


def s1(p):
    return (STAGE_C[0] + (p[0] - S1_OFF[0]) * S1_SCALE, STAGE_C[1] - (p[1] - S1_OFF[1]) * S1_SCALE)


V2 = [s1(v) for v in V3]


def draw_core(cv, alpha=1.0):
    gaps = {}  # edge -> list of params with a gap
    for (i, s, j, t, iover) in X1:
        if iover:
            gaps.setdefault(j, []).append(t)
        else:
            gaps.setdefault(i, []).append(s)
    segs = []
    for e in range(6):
        a, b = V2[e], V2[(e + 1) % 6]
        L = math.dist(a, b)
        g = 13.0 / L
        cuts = [0.0]
        for u in sorted(gaps.get(e, [])):
            cuts += [u - g, u + g]
        cuts.append(1.0)
        for k in range(0, len(cuts), 2):
            u0, u1 = cuts[k], cuts[k + 1]
            segs.append(((a[0] + (b[0] - a[0]) * u0, a[1] + (b[1] - a[1]) * u0),
                         (a[0] + (b[0] - a[0]) * u1, a[1] + (b[1] - a[1]) * u1)))
    cv.blend_cov(cv.cov_capsules(segs, 2.6), STRING, alpha)
    for v in V2:
        if alpha >= 0.999:
            pearl(cv, v[0], v[1], 9.0)
        else:
            cv.disk(v[0], v[1], 9.0, PEARL, alpha)


def draw_ear(cv, i, strength=1.0, pierce=True, flash=0.0):
    tri = [V2[i - 1], V2[i], V2[(i + 1) % 6]]
    cv.polygon(tri, FILL, 0.22 * strength)
    cv.line(tri, 2.0, ACCENT, 0.9 * strength, closed=True)
    if pierce:
        for j, p in EARS[i]:
            q = s1(p)
            if flash > 0:
                cv.ring(q[0], q[1], 7 + 10 * flash, 2.0, ACCENT, 1.0 - 0.7 * flash)
            cv.disk(q[0], q[1], 5.0, ACCENT, strength)
            cv.disk(q[0], q[1], 2.0, (250, 250, 250), strength)


S1_T = "Every ear of a knotted core must be pierced"
S1_L = ["Core: a knotted polygon with 6 corners (a real 6-stick trefoil).",
        "An unpierced ear (shaded) could be cut off, leaving 5 sticks –",
        "too few for any knot. Dots: where the string pierces each ear."]

frames, delays = [], []


def add(cv, d):
    frames.append(cv)
    delays.append(d)


for k in range(3):
    cv = base(1, S1_T, S1_L)
    draw_core(cv, (k + 1) / 3.0)
    add(cv, 8)
ear_order = [0, 2, 4, 1, 3, 5]
for i in ear_order:
    cv = base(1, S1_T, S1_L)
    draw_core(cv)
    draw_ear(cv, i, 1.0, pierce=False)
    add(cv, 10)
    cv = base(1, S1_T, S1_L)
    draw_core(cv)
    draw_ear(cv, i, 1.0, pierce=True, flash=0.6)
    add(cv, 16)
cv = base(1, S1_T, S1_L)
draw_core(cv)
for i in range(6):
    draw_ear(cv, i, 0.45, pierce=True)
cv.text(STAGE_C[0], CAP_Y - 16, "all 6 ears pierced", 12, ACCENT, weight=0.13, align="center")
add(cv, 70)
if preview:
    pv.write_png(os.path.join(preview, "why12_s1.png"), frames[-1])

# ---------------------------------------------------------------- scene 2
# Exact unit-disk configuration (pearl diameter = 1):
#   ear 1: L1 - L2 - L3 (consecutive pearls tangent), ear 2: R1 - R2 - R3.
#   final: tangencies L2R1, L3R1, L3R2, L3R3 (all exactly 1) and unit chord L1L3.
S3_ = math.sqrt(3) / 2
L2, L3 = (-0.5, S3_), (0.0, 0.0)
R_FINAL = [(0.5, S3_), (1.0, 0.0), (0.5, -S3_)]
U2 = 82.0
C2 = (STAGE_C[0] - 0.0 * U2, STAGE_C[1] - 0.05 * U2)


def s2(p):
    return (C2[0] + p[0] * U2, C2[1] - p[1] * U2)


def L1_at(phi_deg):
    a = math.radians(phi_deg)
    return (L2[0] + math.cos(a), L2[1] + math.sin(a))


CONTACTS = [(L3, R_FINAL[1]), (L2, R_FINAL[0]), (L3, R_FINAL[0]), (L3, R_FINAL[2])]
for a, b in CONTACTS + [(L1_at(240), L3)]:
    assert abs(math.dist(a, b) - 1.0) < 1e-12


def draw_s2(dx, phi, nflash, flash_t, chord=0.0):
    cv = base(2, "Two disjoint ears must cross: they jam", [
        "Pushing ear 2 through ear 1 forces four tangencies (1–4)",
        "and a short chord of length exactly 1 between two pearls",
        "that are not neighbours on the string."])
    L1 = L1_at(phi)
    E1 = [L1, L2, L3]
    E2 = [(p[0] + dx, p[1]) for p in R_FINAL]
    for E, lab, off in ((E1, "ear 1", (-1.05, -1.25)), (E2, "ear 2", (0.75, -1.25))):
        pts = [s2(p) for p in E]
        cv.polygon(pts, FILL, 0.20)
    for E in (E1, E2):
        for p in E:
            q = s2(p)
            pearl(cv, q[0], q[1], 0.5 * U2)
        pts = [s2(p) for p in E]
        cv.line(pts, 3.2, STRING, 0.85)
        for q in pts:
            cv.disk(q[0], q[1], 3.6, STRING, 0.9)
    lab1 = s2((-0.55, -0.95))
    lab2 = s2((0.75 + dx, -1.55))
    cv.text(lab1[0], lab1[1], "ear 1", 13, INK2, weight=0.13, align="center")
    cv.text(lab2[0], lab2[1], "ear 2", 13, INK2, weight=0.13, align="center")
    if dx > 0.05:
        a = s2((1.75 + dx, 0.0))
        b = s2((1.30 + dx, 0.0))
        cv.line([a, b], 2.4, ACCENT)
        cv.line([(b[0] + 8, b[1] - 7), b, (b[0] + 8, b[1] + 7)], 2.4, ACCENT)
    for k in range(nflash):
        a, b = CONTACTS[k]
        m = s2(((a[0] + b[0]) / 2, (a[1] + b[1]) / 2))
        t = flash_t if k == nflash - 1 else 1.0
        if t < 1.0:
            for r in range(8):
                ang = math.pi * r / 4 + 0.39
                r0, r1 = 7 + 6 * t, 13 + 12 * t
                cv.line([(m[0] + r0 * math.cos(ang), m[1] + r0 * math.sin(ang)),
                         (m[0] + r1 * math.cos(ang), m[1] + r1 * math.sin(ang))], 2.0, ACCENT, 1.0 - 0.5 * t)
        cv.disk(m[0], m[1], 6.0, ACCENT)
        cv.disk(m[0], m[1], 2.2, (250, 250, 250))
        # number badge offset away from the contact
        ux, uy = b[0] - a[0], b[1] - a[1]
        nx, ny = -uy, ux
        if k == 0:
            nx, ny = 0.0, 1.0
        bp = s2(((a[0] + b[0]) / 2 + 0.24 * nx, (a[1] + b[1]) / 2 + 0.24 * ny))
        cv.disk(bp[0], bp[1], 8.5, (252, 251, 249), 0.95)
        cv.text(bp[0], bp[1] + 4.5, str(k + 1), 9.5, ACCENT, weight=0.16, align="center")
    if chord > 0:
        a, b = s2(L1), s2(L3)
        cv.line([a, b], 3.4, ACCENT, chord)
        m = ((a[0] + b[0]) / 2, (a[1] + b[1]) / 2)
        lp = s2((-1.05, 0.95))
        cv.line([(lp[0] + 4, lp[1] + 6), (m[0] - 6, m[1] - 4)], 1.4, ACCENT, chord)
        cv.text(lp[0], lp[1], "unit chord", 12.5, ACCENT, weight=0.14, align="right", alpha=chord)
        cv.text(lp[0], lp[1] + 17, "(these pearls touch)", 10.5, ACCENT, weight=0.13, align="right",
                alpha=chord)
        cv.disk(a[0], a[1], 4.5, ACCENT, chord)
        cv.disk(b[0], b[1], 4.5, ACCENT, chord)
    return cv


PHI0, PHI1 = 196.0, 240.0
for k in range(8):
    u = k / 7.0
    u = u * u * (3 - 2 * u)
    add(draw_s2(2.3 * (1 - u), PHI0, 0, 0), 8)
for k in range(4):
    add(draw_s2(0.0, PHI0, k + 1, 0.0), 6)
    add(draw_s2(0.0, PHI0, k + 1, 0.6), 10)
for k in range(5):
    u = (k + 1) / 5.0
    u = u * u * (3 - 2 * u)
    add(draw_s2(0.0, PHI0 + (PHI1 - PHI0) * u, 4, 1.0), 8)
add(draw_s2(0.0, PHI1, 4, 1.0, chord=1.0), 95)
if preview:
    pv.write_png(os.path.join(preview, "why12_s2.png"), frames[-1])

# ---------------------------------------------------------------- scene 3
# Necklace loop with its knotted part hidden in a box; bump X-a-b-c-Y, |XY| = 1.
U3 = 60.0
C3 = (STAGE_C[0], STAGE_C[1] + 0.95 * U3)


def s3(p):
    return (C3[0] + p[0] * U3, C3[1] - p[1] * U3)


# loop: scaled oval; X, Y at the top with |XY| = 1; K_LOOP unit chords lead from
# X around the oval back to Y exactly (oval scale LAM solved by bisection), so
# every pair of string-neighbours is exactly tangent. Before the shortcut the
# necklace has K_LOOP + 1 + 3 pearls, afterwards K_LOOP + 1.
RX0, RY0 = 2.55, 1.55
K_LOOP = 8


def oval(t, lam):
    return (lam * RX0 * math.cos(t), lam * RY0 * math.sin(t))


def step(t, lam):
    lo, hi = 0.0, 2.0
    p = oval(t, lam)
    for _ in range(70):
        mid = (lo + hi) / 2
        if math.dist(p, oval(t + mid, lam)) < 1.0:
            lo = mid
        else:
            hi = mid
    return t + (lo + hi) / 2


def chain(lam):
    lo, hi = math.pi / 2, math.pi
    for _ in range(80):
        mid = (lo + hi) / 2
        if 2 * abs(lam * RX0 * math.cos(mid)) < 1.0:
            lo = mid
        else:
            hi = mid
    tX = (lo + hi) / 2
    tY = math.pi - tX + 2 * math.pi
    ts = [tX]
    for _ in range(K_LOOP):
        ts.append(step(ts[-1], lam))
    return ts, tY


lo, hi = 0.4, 1.6
for _ in range(80):
    LAM = (lo + hi) / 2
    ts, tY = chain(LAM)
    if ts[-1] < tY:
        hi = LAM   # chain falls short of Y -> oval too large
    else:
        lo = LAM
LAM = (lo + hi) / 2
ts, tY = chain(LAM)
LOOP = [oval(t, LAM) for t in ts[:-1]]   # X, ..., pearl before Y
Xp, Yp = LOOP[0], oval(tY, LAM)
assert abs(math.dist(Xp, Yp) - 1.0) < 1e-6
assert abs(math.dist(LOOP[-1], Yp) - 1.0) < 1e-6, math.dist(LOOP[-1], Yp)
for k in range(len(LOOP) - 1):
    assert abs(math.dist(LOOP[k], LOOP[k + 1]) - 1.0) < 1e-6
_th = math.radians(101.5)
_a = (Xp[0] + math.cos(_th), Xp[1] + math.sin(_th))
_b = (0.0, _a[1] + math.sqrt(1 - _a[0] ** 2))
_c = (-_a[0], _a[1])
BUMP = [_a, _b, _c]
RING_ALL = LOOP + [Yp] + BUMP[::-1]
for i in range(len(RING_ALL)):
    for j in range(i + 1, len(RING_ALL)):
        assert math.dist(RING_ALL[i], RING_ALL[j]) > 1.0 - 1e-6, (i, j)
assert abs(math.dist(Xp, _a) - 1) < 1e-9 and abs(math.dist(_a, _b) - 1) < 1e-9
RXL, RYL = LAM * RX0, LAM * RY0
BOX = (-0.72 * RXL, -RYL - 0.72, 0.72 * RXL, -0.2 * RYL)  # x0, y0, x1, y1 in units


def draw_s3(fade, chord, note):
    cv = base(3, "The unit chord gives a shortcut", [
        "Re-thread the string along the unit chord: the necklace",
        "closes up with fewer pearls and is still knotted – contradicting",
        "minimality. Hence no knotted necklace has ≤ 12 pearls."])
    ring = LOOP + [Yp]
    # string (thin) along loop (drawn under pearls)
    pts = [s3(p) for p in ring]
    bump = [s3(p) for p in BUMP]
    cv.line(pts, 2.6, STRING, 0.8)
    if fade < 1.0:
        cv.line([pts[-1]] + bump[::-1] + [pts[0]], 2.6, STRING, 0.8 * (1 - fade))
    for p in ring:
        q = s3(p)
        pearl(cv, q[0], q[1], 0.5 * U3)
    if fade < 1.0:
        for q in bump:
            pearl(cv, q[0], q[1], 0.5 * U3, alpha=1.0 - fade)
    # knot box
    x0, y0 = s3((BOX[0], BOX[3]))
    x1, y1 = s3((BOX[2], BOX[1]))
    cv.fill_rect(x0, y0, x1, y1, (252, 251, 249), 0.97)
    cv.line([(x0, y0), (x1, y0), (x1, y1), (x0, y1)], 2.0, INK2, 1.0, closed=True)
    cv.text((x0 + x1) / 2, (y0 + y1) / 2 - 2, "knotted part", 14, INK, weight=0.13, align="center")
    cv.text((x0 + x1) / 2, (y0 + y1) / 2 + 18, "(not drawn)", 11, INK2, weight=0.12, align="center")
    if chord > 0:
        a, b = s3(Xp), s3(Yp)
        cv.line([a, b], 3.6, ACCENT, chord)
        cv.disk(a[0], a[1], 4.5, ACCENT, chord)
        cv.disk(b[0], b[1], 4.5, ACCENT, chord)
        lp = s3((0.0, Xp[1] - 0.82))
        cv.text(lp[0], lp[1], "unit chord", 12.5, ACCENT, weight=0.14, align="center", alpha=chord)
    if note:
        cv.text(C3[0], HEAD + 34, note, 14, ACCENT, weight=0.14, align="center")
    return cv


add(draw_s3(0.0, 0.0, ""), 45)
add(draw_s3(0.0, 0.6, ""), 6)
add(draw_s3(0.0, 1.0, ""), 45)
for k in range(5):
    add(draw_s3((k + 1) / 5.0, 1.0, ""), 8)
add(draw_s3(1.0, 1.0, "fewer pearls, still knotted → contradiction"), 110)
if preview:
    pv.write_png(os.path.join(preview, "why12_s3a.png"), frames[-7])
    pv.write_png(os.path.join(preview, "why12_s3.png"), frames[-1])

# ---------------------------------------------------------------- end card
cv = pv.Canvas(W, H, BG)
cy = H / 2 - 40
# a ring of 12 pearls, unknotted
UR = 13.0  # pearl radius (px): a planar ring of 12 exactly tangent pearls (unknotted)
for k in range(12):
    a = 2 * math.pi * k / 12
    r = (2 * UR) * 0.5 / math.sin(math.pi / 12)
    pearl(cv, W / 2 + r * math.cos(a), cy - 118 + r * math.sin(a), UR)
cv.text(W / 2, cy + 40, "≤ 12 pearls:", 34, INK, weight=0.13, align="center")
cv.text(W / 2, cy + 92, "no knot possible", 34, INK, weight=0.13, align="center")
cv.text(W / 2, cy + 128, "(new theorem)", 17, ACCENT, weight=0.14, align="center")
cv.fill_rect(W / 2 - 120, cy + 156, W / 2 + 120, cy + 157, (200, 198, 192))
cv.text(W / 2, cy + 186, "13 ≤ p(trefoil) ≤ 15", 17, INK2, weight=0.13, align="center")
cv.text(W / 2, H - 22, "schematic animation · congruent tangent non-overlapping balls in R3", 10.5, INK2,
        weight=0.12, align="center")
add(cv, 190)
if preview:
    pv.write_png(os.path.join(preview, "why12_end.png"), frames[-1])

os.makedirs(outdir, exist_ok=True)
path = os.path.join(outdir, "why12_cannot_knot.gif")
n = pv.write_gif(path, frames, delays, sample_every=1)
print("wrote", path, n, "bytes;", len(frames), "frames;", sum(delays) / 100.0, "s")

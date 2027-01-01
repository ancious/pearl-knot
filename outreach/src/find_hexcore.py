"""Find a C3-symmetric 6-stick trefoil polygon to use as the schematic 'core'
in why12_cannot_knot.gif, and verify (a) its projection is an alternating
3-crossing diagram, (b) every ear triangle (v[i-1], v[i], v[i+1]) is pierced
by a non-adjacent edge. Pure Python.
"""
import math


def make(delta, rho, h):
    V = []
    for k in range(6):
        th = math.radians(k * 240 + (delta if k % 2 else 0))
        R = rho if k % 2 else 1.0
        z = -h if k % 2 else h
        V.append((R * math.cos(th), R * math.sin(th), z))
    return V


def seg_x(a, b, c, d):
    (x1, y1), (x2, y2), (x3, y3), (x4, y4) = a[:2], b[:2], c[:2], d[:2]
    den = (x2 - x1) * (y4 - y3) - (y2 - y1) * (x4 - x3)
    if abs(den) < 1e-12:
        return None
    s = ((x3 - x1) * (y4 - y3) - (y3 - y1) * (x4 - x3)) / den
    t = ((x3 - x1) * (y2 - y1) - (y3 - y1) * (x2 - x1)) / den
    if 1e-9 < s < 1 - 1e-9 and 1e-9 < t < 1 - 1e-9:
        return s, t
    return None


def crossings(V):
    n = len(V)
    out = []
    for i in range(n):
        for j in range(i + 2, n):
            if i == 0 and j == n - 1:
                continue
            r = seg_x(V[i], V[(i + 1) % n], V[j], V[(j + 1) % n])
            if r:
                s, t = r
                zi = V[i][2] + s * (V[(i + 1) % n][2] - V[i][2])
                zj = V[j][2] + t * (V[(j + 1) % n][2] - V[j][2])
                out.append((i, s, j, t, zi > zj))
    return out


def alternating(V, X):
    # walk along polygon, record over/under sequence
    ev = []
    for (i, s, j, t, iover) in X:
        ev.append((i + s, iover))
        ev.append((j + t, not iover))
    ev.sort()
    seq = [o for _, o in ev]
    return all(seq[k] != seq[(k + 1) % len(seq)] for k in range(len(seq)))


def seg_tri(p, q, a, b, c):
    # Moller-Trumbore segment/triangle
    e1 = [b[k] - a[k] for k in range(3)]
    e2 = [c[k] - a[k] for k in range(3)]
    d = [q[k] - p[k] for k in range(3)]
    def cross(u, v):
        return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])
    def dot(u, v):
        return sum(u[k] * v[k] for k in range(3))
    pv = cross(d, e2)
    det = dot(e1, pv)
    if abs(det) < 1e-12:
        return None
    tv = [p[k] - a[k] for k in range(3)]
    u = dot(tv, pv) / det
    qv = cross(tv, e1)
    v = dot(d, qv) / det
    t = dot(e2, qv) / det
    if u > 0 and v > 0 and u + v < 1 and 0 < t < 1:
        return [p[k] + t * d[k] for k in range(3)]
    return None


def ears_pierced(V):
    n = len(V)
    res = []
    for i in range(n):
        a, b, c = V[i - 1], V[i], V[(i + 1) % n]
        hits = []
        for j in range(n):
            if j in ((i - 2) % n, (i - 1) % n, i, (i + 1) % n):
                continue  # edges touching the ear
            r = seg_tri(V[j], V[(j + 1) % n], a, b, c)
            if r:
                hits.append((j, r))
        res.append(hits)
    return res


best = None
for di in range(-170, 171, 5):
    for ri in range(2, 30):
        rho = ri / 10
        V = make(di, rho, 0.6)
        X = crossings(V)
        if len(X) != 3 or not alternating(V, X):
            continue
        E = ears_pierced(V)
        if all(E):
            # prefer well-separated crossings (min edge-crossing-parameter distance to vertex)
            margin = min(min(s, 1 - s, t, 1 - t) for (_, s, _, t, _) in X)
            if margin < 0.2:
                continue
            ang = 90.0
            for (i, s, j, t, _) in X:
                a = [V[(i + 1) % 6][k] - V[i][k] for k in range(2)]
                b = [V[(j + 1) % 6][k] - V[j][k] for k in range(2)]
                c = abs(a[0] * b[0] + a[1] * b[1]) / math.hypot(*a) / math.hypot(*b)
                ang = min(ang, math.degrees(math.acos(min(1, c))))
            if best is None or ang > best[0]:
                best = (ang, di, rho)
print("best (margin, delta_deg, rho):", best)
if best:
    V = make(best[1], best[2], 0.6)
    print("vertices:")
    for v in V:
        print("  (%.4f, %.4f, %.4f)" % v)
    print("crossings:", crossings(V))
    for i, hits in enumerate(ears_pierced(V)):
        print("ear at v%d pierced by edges" % i, [(j, tuple(round(x, 4) for x in p)) for j, p in hits])

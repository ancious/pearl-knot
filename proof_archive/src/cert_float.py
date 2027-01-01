"""Independent floating-point verification of the fifteen-pearl certificate
(implementation 2: numpy; distinct code path from cert_exact.py).

Recomputes the distance histogram in floating point, embeds the points
in R^3, and determines the knot type by the Goeritz-like crossing-count
determinant over random projections (trefoil <=> determinant 3).
"""
import numpy as np
from collections import Counter

B = [(-6, 6, 0), (-3, -3, 0), (0, -6, 3), (5, -11, 2), (8, -2, 2)]

def R(p):
    return ((-p[0] + p[1]) / 2, (-3 * p[0] - p[1]) / 2, p[2])

pts = [tuple(map(float, p)) for p in B]
pts += [R(p) for p in pts[:5]]
pts += [R(p) for p in pts[5:10]]
n = len(pts)
E = np.array([[p[0] * 3 ** .5, p[1], p[2] * 8 ** .5] for p in pts]) / 108 ** .5

def crossings(P, Rm):
    n = len(P); Q = P @ Rm; xs = []
    for i in range(n):
        for j in range(i + 2, n):
            if i == 0 and j == n - 1:
                continue
            a, b = Q[i, :2], Q[(i + 1) % n, :2]
            c, d = Q[j, :2], Q[(j + 1) % n, :2]
            M = np.array([b - a, c - d]).T
            if abs(np.linalg.det(M)) < 1e-13:
                continue
            s, t = np.linalg.solve(M, c - a)
            if 0 < s < 1 and 0 < t < 1:
                zi = Q[i, 2] + s * (Q[(i + 1) % n, 2] - Q[i, 2])
                zj = Q[j, 2] + t * (Q[(j + 1) % n, 2] - Q[j, 2])
                xs.append((i + s, j + t, zi > zj))
    return xs

def determinant(P, Rm):
    """Determinant of the knot diagram seen in projection Rm (pd-code style)."""
    xs = crossings(P, Rm); k = len(xs)
    if k < 3:
        return 1
    ev = []
    for c, (pi, pj, io) in enumerate(xs):
        ev.append((pi, c, io)); ev.append((pj, c, not io))
    ev.sort()
    unders = [(pos, c) for pos, c, over in ev if not over]
    m = len(unders)
    def arc_at(pos):
        idx = None
        for a, (up, c) in enumerate(unders):
            if up < pos:
                idx = a
        return (m - 1) if idx is None else idx
    M = np.zeros((k, m))
    for c, (pi, pj, io) in enumerate(xs):
        op, up = (pi, pj) if io else (pj, pi)
        a_out = [a for a, (u, cc) in enumerate(unders) if cc == c][0]
        M[c, arc_at(op)] += 2
        M[c, arc_at(up - 1e-12)] -= 1
        M[c, a_out] -= 1
    return int(round(abs(np.linalg.det(M[1:, 1:]))))

def rot(rng):
    q, r = np.linalg.qr(rng.normal(size=(3, 3)))
    return q * np.sign(np.diag(r))

def main():
    ok = True
    d2s = [3 * (pts[i][0] - pts[j][0]) ** 2 + (pts[i][1] - pts[j][1]) ** 2
           + 8 * (pts[i][2] - pts[j][2]) ** 2
           for i in range(n) for j in range(i + 1, n)]
    hist = sorted((int(round(k)), v) for k, v in Counter(d2s).items())
    expected_hist = [(108, 42), (216, 9), (288, 6), (300, 3), (324, 15),
                     (396, 12), (432, 3), (588, 6), (684, 6), (768, 3)]
    ok &= hist == expected_hist
    print("float histogram matches Table A1:", hist == expected_hist, hist)
    edge_ok = all(abs(3 * (pts[i][0] - pts[(i + 1) % n][0]) ** 2
                      + (pts[i][1] - pts[(i + 1) % n][1]) ** 2
                      + 8 * (pts[i][2] - pts[(i + 1) % n][2]) ** 2 - 108) < 1e-9
                  for i in range(n))
    ok &= edge_ok
    print("all cyclic edges unit length:", edge_ok)
    rng = np.random.default_rng(1)
    dets = {determinant(E, rot(rng)) for _ in range(20)}
    ok &= dets == {3}
    print("knot determinant over 20 random projections:", dets, "(trefoil = 3)")
    print("CERT_FLOAT:", "PASS" if ok else "FAIL")
    return ok

if __name__ == "__main__":
    raise SystemExit(0 if main() else 1)

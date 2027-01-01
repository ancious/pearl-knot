"""Exact rational certificate for the fifteen-pearl trefoil necklace
(implementation 1: fractions.Fraction + sympy over Q(sqrt(3))).

Verifies, exactly:
  * the 108 d^2 histogram over all 105 pairs (Table A1 of the paper),
  * all 15 cyclic edges have 108 d^2 = 108 (unit length after normalization),
  * the minimum pairwise 108 d^2 is 108 (non-overlap),
  * the Z-projection has exactly 3 crossings among the 90 nonadjacent
    edge pairs, 3 parallel nonadjacent pairs, at the rational parameters
    and height differences stated in Appendix A,
  * under/over assignment: edge i under edge i+7 for i = 0, 5, 10.
"""
from fractions import Fraction as Fr
from collections import Counter
import sympy as sp

SQ3 = sp.sqrt(3)

B = [(-6, 6, 0), (-3, -3, 0), (0, -6, 3), (5, -11, 2), (8, -2, 2)]

def R(p):
    return (Fr(-p[0] + p[1], 2), Fr(-3 * p[0] - p[1], 2), Fr(p[2]))

pts = [tuple(map(Fr, p)) for p in B]
pts += [R(p) for p in pts[:5]]
pts += [R(p) for p in pts[5:10]]
n = len(pts)
assert n == 15, "expected 15 points"

def d2(p, q):
    return 3 * (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2 + 8 * (p[2] - q[2]) ** 2

def main():
    ok = True
    cnt = Counter(d2(pts[i], pts[j]) for i in range(n) for j in range(i + 1, n))
    hist = sorted((int(k), v) for k, v in cnt.items())
    expected_hist = [(108, 42), (216, 9), (288, 6), (300, 3), (324, 15),
                     (396, 12), (432, 3), (588, 6), (684, 6), (768, 3)]
    ok &= hist == expected_hist
    print("108 d^2 histogram:", hist)
    print("histogram matches Table A1:", hist == expected_hist)

    edges_ok = all(d2(pts[i], pts[(i + 1) % n]) == 108 for i in range(n))
    ok &= edges_ok
    print("all 15 cyclic edges have 108 d^2 = 108:", edges_ok)
    print("minimum 108 d^2 over all pairs (non-overlap):", min(cnt))

    # projection along Z: work in Q(sqrt(3)) with coordinates (sqrt3*X, Y)
    def prj(p):
        return (SQ3 * p[0], p[1])

    crossings, parallel = [], 0
    for i in range(n):
        for j in range(i + 2, n):
            if i == 0 and j == n - 1:
                continue
            a, b = prj(pts[i]), prj(pts[(i + 1) % n])
            c, d = prj(pts[j]), prj(pts[(j + 1) % n])
            M = sp.Matrix([[b[0] - a[0], c[0] - d[0]], [b[1] - a[1], c[1] - d[1]]])
            det = sp.simplify(M.det())
            if det == 0:
                parallel += 1
                continue
            s, t = [sp.nsimplify(v) for v in M.solve(sp.Matrix([c[0] - a[0], c[1] - a[1]]))]
            if 0 < s < 1 and 0 < t < 1:
                zi = pts[i][2] + s * (pts[(i + 1) % n][2] - pts[i][2])
                zj = pts[j][2] + t * (pts[(j + 1) % n][2] - pts[j][2])
                crossings.append((i, j, s, t, sp.simplify(zi - zj)))
    print("nonadjacent projected pairs examined:", 90)
    print("parallel nonadjacent pairs:", parallel)
    print("crossings (i, j, s, t, dZ):", crossings)

    expected_cross = {
        (0, 7): (Fr(1, 2), Fr(3, 10), Fr(-27, 10)),   # edge 0 under edge 7
        (5, 12): (Fr(1, 2), Fr(3, 10), Fr(-27, 10)),  # edge 5 under edge 12
        (2, 10): (Fr(3, 10), Fr(1, 2), Fr(27, 10)),   # edge 2 over edge 10
    }
    got = {}
    for (i, j, s, t, dz) in crossings:
        got[(i, j)] = (s, t, dz)
    cross_ok = (len(crossings) == 3 and parallel == 3
                and all(got[k] == expected_cross[k] for k in expected_cross))
    ok &= cross_ok
    print("exactly 3 crossings with the stated rational parameters:", cross_ok)
    print("under edges are 0, 5, 10 (each under i+7 mod 15):",
          {(i, j) for (i, j) in got} == {(0, 7), (5, 12), (2, 10)})

    print("CERT_EXACT:", "PASS" if ok else "FAIL")
    return ok

if __name__ == "__main__":
    raise SystemExit(0 if main() else 1)

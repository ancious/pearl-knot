"""Exact verification of the cospherical trefoil example of Appendix B.

All checks are exact: integer arithmetic for norms and 4x4 minors
(explicit cofactor expansion), sympy rationals for the projected
crossings, signs and height differences.
"""
from fractions import Fraction as Fr
from itertools import combinations
from collections import Counter
import sympy as sp

V = [(5, 0, 1), (0, 5, -1), (-3, -4, 1), (4, -3, -1), (-3, 4, 1), (-4, -3, -1)]

def det4_int(cols):
    """Exact determinant of the 4x4 integer matrix with rows `cols`."""
    import numpy as np
    m = np.array(cols, dtype=object)
    # integer cofactor expansion (Leibniz over 24 permutations)
    import itertools
    total = 0
    for perm in itertools.permutations(range(4)):
        sign = 1
        p = list(perm)
        for a in range(4):
            for b in range(a + 1, 4):
                if p[a] > p[b]:
                    sign = -sign
        term = sign
        for r in range(4):
            term *= m[r][p[r]]
        total += term
    return total

def main():
    ok = True
    norms = {x * x + y * y + z * z for (x, y, z) in V}
    ok &= norms == {26}
    print("squared norms:", sorted(norms), "(all 26: cospherical)")

    cnt = Counter()
    for quad in combinations(range(6), 4):
        rows = [[V[i][0], V[i][1], V[i][2], 1] for i in quad]
        cnt[abs(det4_int(rows))] += 1
    minors = sorted(cnt.items())
    ok &= minors == [(64, 4), (96, 2), (128, 7), (160, 2)]
    print("4x4 minor histogram (exact integers):", minors)

    def cross(i, j):
        a = [sp.Integer(V[i][0]), sp.Integer(V[i][1])]
        b = [sp.Integer(V[(i + 1) % 6][0]), sp.Integer(V[(i + 1) % 6][1])]
        c = [sp.Integer(V[j][0]), sp.Integer(V[j][1])]
        d = [sp.Integer(V[(j + 1) % 6][0]), sp.Integer(V[(j + 1) % 6][1])]
        M = sp.Matrix([[b[0] - a[0], c[0] - d[0]], [b[1] - a[1], c[1] - d[1]]])
        if M.det() == 0:
            return None
        s, t = M.solve(sp.Matrix([c[0] - a[0], c[1] - a[1]]))
        if not (0 < s < 1 and 0 < t < 1):
            return None
        zi = V[i][2] + s * (V[(i + 1) % 6][2] - V[i][2])
        zj = V[j][2] + t * (V[(j + 1) % 6][2] - V[j][2])
        return s, t, sp.simplify(zi - zj)

    found = {}
    for i in range(6):
        for j in range(i + 2, 6):
            if i == 0 and j == 5:
                continue
            r = cross(i, j)
            if r is not None:
                found[(i, j)] = r
    expected = {(1, 3): (Fr(1, 3), Fr(5, 7), Fr(-16, 21)),
                (1, 5): (Fr(5, 6), Fr(1, 6), Fr(4, 3)),
                (3, 5): (Fr(2, 7), Fr(2, 3), Fr(-16, 21))}
    ok &= all(found[k] == expected[k] for k in expected) and set(found) == set(expected)
    print("projected crossings (edges, s, t, dZ) -- exact rationals:")
    for k, v in sorted(found.items()):
        print("   ", k, v)
    opp = {(0, 3), (1, 4), (2, 5)}
    ok &= not (set(found) & opp)
    print("crossing pairs:", sorted(found), "-- none opposite:", not (set(found) & opp))
    print("COSPHERICAL_EXAMPLE:", "PASS" if ok else "FAIL")
    return ok

if __name__ == "__main__":
    raise SystemExit(0 if main() else 1)

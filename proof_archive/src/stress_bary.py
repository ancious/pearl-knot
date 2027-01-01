"""Lemma-7 stress test, implementation B: closed-form barycentric slack
(numpy only; independent of the LP formulation in stress_lp.py).

For each edge, the optimal witness sphere is computed by enumerating the
generic basic solutions: the circumcenter of the edge together with two
exterior vertices, kept when the barycentric weights of the two vertices
have equal sign (center on the correct side), with the slack evaluated in
closed form.  Knottedness is tested by the six-ear piercing criterion
(equivalent, for generic hexagons, to the projection determinant).

Fixed seed; reproduces the numbers of Appendix B of the paper.
"""
import numpy as np

rng = np.random.default_rng(20261230)

def unit(P):
    P = P - P.mean(1, keepdims=True)
    return P / np.sqrt((P * P).sum(2).mean(1))[:, None, None]

def check(P):
    m = (P + np.roll(P, -1, 1)) / 2
    e = P - m
    r2 = (e * e).sum(-1)
    score = np.full(len(P), np.inf)
    hit = np.zeros(P.shape[:2], bool)
    for omit in range(2, 6):
        a, b, c = [np.roll(P, -k, 1) - m for k in range(2, 6) if k != omit]
        l, u, v = [(np.cross(x, y) * e).sum(-1) for x, y in [(b, c), (c, a), (a, b)]]
        s = l + u + v
        good = (l * u > 0) & (l * v > 0)
        triples = [(l, a), (u, b), (v, c)]
        h = sum(w * (x * x).sum(-1) for w, x in triples) / s - r2
        score = np.minimum(score, np.where(good, h, np.inf).min(1))
        if omit in (2, 5):
            t = sum(w * (x * e).sum(-1) for w, x in triples) / s
            hit |= np.roll(good & (abs(t) < r2), 4 if omit == 2 else 3, 1)
    return score, hit.all(1)


def equiv_check(N=20000, rev=300):
    """Cross-check the six-ear piercing test against the random-projection
    determinant test (two independent knottedness criteria)."""
    import numpy as np
    rng2 = np.random.default_rng(4242)
    def rot():
        q, r = np.linalg.qr(rng2.normal(size=(3, 3)))
        return q * np.sign(np.diag(r))
    def crossings(P, Rm):
        n = len(P); Q = P @ Rm; xs = []
        for i in range(n):
            for j in range(i + 2, n):
                if i == 0 and j == n - 1: continue
                a, b = Q[i, :2], Q[(i + 1) % n, :2]; c, d = Q[j, :2], Q[(j + 1) % n, :2]
                M = np.array([b - a, c - d]).T
                if abs(np.linalg.det(M)) < 1e-13: continue
                s, t = np.linalg.solve(M, c - a)
                if 0 < s < 1 and 0 < t < 1:
                    zi = Q[i, 2] + s * (Q[(i + 1) % n, 2] - Q[i, 2])
                    zj = Q[j, 2] + t * (Q[(j + 1) % n, 2] - Q[j, 2])
                    xs.append((i + s, j + t, zi > zj))
        return xs
    def det1(P, Rm):
        xs = crossings(P, Rm); k = len(xs)
        if k < 3: return 1
        ev = []
        for c, (pi, pj, io) in enumerate(xs):
            ev.append((pi, c, io)); ev.append((pj, c, not io))
        ev.sort()
        unders = [(pos, c) for pos, c, over in ev if not over]; m = len(unders)
        def arc_at(pos):
            idx = None
            for a, (up, c) in enumerate(unders):
                if up < pos: idx = a
            return (m - 1) if idx is None else idx
        M = np.zeros((k, m))
        for c, (pi, pj, io) in enumerate(xs):
            op, up = (pi, pj) if io else (pj, pi)
            a_out = [a for a, (u, cc) in enumerate(unders) if cc == c][0]
            M[c, arc_at(op)] += 2; M[c, arc_at(up - 1e-12)] -= 1; M[c, a_out] -= 1
        return int(round(abs(np.linalg.det(M[1:, 1:]))))
    P = unit(rng2.normal(size=(N, 6, 3)))
    s, h = check(P)
    fwd = 0
    for i in np.where(h)[0]:
        if det1(P[i], rot()) != 1 and det1(P[i], rot()) != 1:
            fwd += 1
    print(f"equivalence forward: {int(h.sum())} piercing-knotted, "
          f"{fwd} also determinant-knotted (mismatches {int(h.sum()) - fwd})")
    rev_mis = 0; got = 0; tries = 0
    while got < rev and tries < 10 * rev * 40:
        Q = rng2.normal(size=(6, 3))
        tries += 1
        if det1(Q, rot()) != 1 and det1(Q, rot()) != 1:
            got += 1
            _, hh = check(unit(Q[None, :, :]))
            if not hh[0]: rev_mis += 1
    print(f"equivalence reverse: {got} determinant-knotted checked, "
          f"{rev_mis} piercing disagreements")
    return fwd == int(h.sum()) and rev_mis == 0

def main(N=100000, starts=120, steps=300):
    ok = True
    P = unit(rng.normal(size=(N, 6, 3)))
    s, h = check(P)
    n_pos, n_knot = int((s > 0).sum()), int(h.sum())
    frac_control = n_pos / N
    print(f"control: {n_pos}/{N} = {frac_control:.4f} have all six slacks > 0 "
          f"(paper: about 61.8%)")
    print(f"knotted (six-ear piercing test): {n_knot}/{N} = {n_knot/N:.4f} "
          f"(paper: about 0.37%)")

    P = P[h][:starts]
    s, _ = check(P)
    for step in np.geomspace(.08, .0005, steps):
        Q = unit(P + step * rng.normal(size=P.shape))
        v, hh = check(Q)
        okk = hh & (v > s)
        P[okk], s[okk] = Q[okk], v[okk]
    best = float(s.max())
    print(f"hill climb over {starts} knotted starts x {steps} steps:")
    print(f"  max of min slack = {best:.3e}  (median {float(np.median(s)):.3e}, "
          f"90th pct {float(np.quantile(s, .9)):.3e})")
    ok &= best < 0
    print("no knotted hexagon with positive minimum slack found:", best < 0)
    ok &= equiv_check()
    print("STRESS_BARY:", "PASS" if ok else "FAIL")
    return ok, best, frac_control

if __name__ == "__main__":
    raise SystemExit(0 if main()[0] else 1)

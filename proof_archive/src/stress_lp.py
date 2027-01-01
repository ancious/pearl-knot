"""Lemma-7 stress test, implementation A: linear programming (scipy).

For each edge of a hexagon, computes the optimized witness slack s_e by
linear programming (duality of the barycentric formulation), and reports
  * the control statistic: fraction of random Gaussian hexagons with all
    six slacks > 0,
  * the knotted fraction,
  * the hill-climbed minimum slack over knotted starts (fixed seed).

Deterministic given the seed. No knotted hexagon with positive minimum
slack is ever found, in accordance with Corollary 5.2 (zero-slack
characterization) of the paper.
"""
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(5)

def rot():
    q, r = np.linalg.qr(rng.normal(size=(3, 3)))
    return q * np.sign(np.diag(r))

def crossings(P, R):
    n = len(P); Q = P @ R; xs = []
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

def determinant(P, R):
    xs = crossings(P, R); k = len(xs)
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

def knotted(P):
    return determinant(P, rot()) != 1 and determinant(P, rot()) != 1

def edge_slack(P, j):
    n = len(P); yj, yk = P[j], P[(j + 1) % n]
    A_eq = [np.r_[2 * (yk - yj), 0]]; b_eq = [yk @ yk - yj @ yj]
    A_ub, b_ub = [], []
    for k in range(n):
        if k in (j, (j + 1) % n):
            continue
        A_ub.append(np.r_[2 * (P[k] - yj), 1.0]); b_ub.append(P[k] @ P[k] - yj @ yj)
    r = linprog([0, 0, 0, -1], A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq,
                bounds=[(-1e3, 1e3)] * 3 + [(-10, 10)], method="highs")
    return -r.fun if r.status == 0 else -10.0

def min_slack(P):
    P = (P - P.mean(0)) / np.sqrt(((P - P.mean(0)) ** 2).sum(1).mean())
    return min(edge_slack(P, j) for j in range(len(P)))

def main(starts=120, steps=300, control=20000):
    ok = True
    ctrl = 0
    for _ in range(control):
        P = rng.normal(size=(6, 3))
        P = (P - P.mean(0)) / np.sqrt(((P - P.mean(0)) ** 2).sum(1).mean())
        if min_slack(P) > 0:
            ctrl += 1
    frac_control = ctrl / control
    print(f"control: {frac_control:.3f} of Gaussian hexagons have all six slacks > 0"
          f" (paper: about 61%)")

    best = -np.inf; hist = []
    for s in range(starts):
        while True:
            P = rng.normal(size=(6, 3))
            if knotted(P):
                break
        cur = min_slack(P); step = 0.3
        for it in range(steps):
            Q = P + step * rng.normal(size=P.shape)
            if not knotted(Q):
                step *= 0.97
                continue
            v = min_slack(Q)
            if v > cur:
                P, cur = Q, v
            else:
                step *= 0.995
        best = max(best, cur); hist.append(cur)
    q = np.quantile(hist, [0.5, 0.9, 1.0])
    print(f"hill climb over {starts} knotted starts x {steps} steps:")
    print(f"  sup of min slack = {best:.3e}  (median {q[0]:.3e}, 90th pct {q[1]:.3e})")
    ok &= best < 0
    print("no knotted hexagon with positive minimum slack found:", best < 0)
    print("STRESS_LP:", "PASS" if ok else "FAIL")
    return ok, best, frac_control

if __name__ == "__main__":
    import sys
    starts = int(sys.argv[1]) if len(sys.argv) > 1 else 120
    raise SystemExit(0 if main(starts=starts)[0] else 1)

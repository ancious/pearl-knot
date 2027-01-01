"""Independent check of pearl15_coords.json (pure Python, no deps).

Usage: python3 -I check_geometry.py path/to/pearl15_coords.json
"""
import itertools
import json
import math
import sys

d = json.load(open(sys.argv[1]))
P = d["points"]
n = len(P)


def dist(a, b):
    return math.dist(P[a], P[b])


pairs = list(itertools.combinations(range(n), 2))
unit = [(i, j) for i, j in pairs if abs(dist(i, j) - 1) < 1e-9]
print("n =", n)
print("unit-distance pairs:", len(unit))
print("min pairwise center distance: %.15f" % min(dist(i, j) for i, j in pairs))
cyc = set(tuple(sorted(e)) for e in d["cyclic_edges"])
ex = set(tuple(sorted(e)) for e in d["extra_tangencies"])
print("cyclic edges:", len(cyc), " extra tangencies:", len(ex))
print("cyclic ∪ extra == all unit pairs:", cyc | ex == set(unit), " overlap:", cyc & ex)
print("max |edge length - 1|: %.2e" % max(abs(dist(i, j) - 1) for i, j in cyc))


def rot(p, a):
    c, s = math.cos(a), math.sin(a)
    return (c * p[0] - s * p[1], s * p[0] + c * p[1], p[2])


for k in (5, 10):
    for sgn in (1, -1):
        err = max(math.dist(rot(P[i], sgn * 2 * math.pi / 3), P[(i + k) % n]) for i in range(n))
        print("C3 test: rotate %+d*120deg, index shift %d -> max err %.2e" % (sgn, k, err))

for c in d["under_over_crossings_zproj"]:
    u, o, s, t = c["under"], c["over"], c["s_under"], c["t_over"]
    A = [P[u][k] + s * (P[(u + 1) % n][k] - P[u][k]) for k in range(3)]
    B = [P[o][k] + t * (P[(o + 1) % n][k] - P[o][k]) for k in range(3)]
    print("crossing under edge %d / over edge %d: xy=(%.4f,%.4f) gap=%.2e  z_under=%.4f z_over=%.4f"
          % (u, o, A[0], A[1], math.hypot(A[0] - B[0], A[1] - B[1]), A[2], B[2]))

# brute-force: all crossings of the z-projection
def seg_x(a, b, c, e):
    (x1, y1), (x2, y2), (x3, y3), (x4, y4) = a, b, c, e
    den = (x2 - x1) * (y4 - y3) - (y2 - y1) * (x4 - x3)
    if abs(den) < 1e-12:
        return None
    s = ((x3 - x1) * (y4 - y3) - (y3 - y1) * (x4 - x3)) / den
    t = ((x3 - x1) * (y2 - y1) - (y3 - y1) * (x2 - x1)) / den
    if 1e-9 < s < 1 - 1e-9 and 1e-9 < t < 1 - 1e-9:
        return s, t
    return None


found = []
for i in range(n):
    for j in range(i + 2, n):
        if i == 0 and j == n - 1:
            continue
        r = seg_x(P[i][:2], P[(i + 1) % n][:2], P[j][:2], P[(j + 1) % n][:2])
        if r:
            s, t = r
            zi = P[i][2] + s * (P[(i + 1) % n][2] - P[i][2])
            zj = P[j][2] + t * (P[(j + 1) % n][2] - P[j][2])
            found.append((i, j, round(s, 4), round(t, 4), "edge %d over" % (i if zi > zj else j)))
print("all transverse crossings of z-projection:", found)
print("z range: %.4f .. %.4f" % (min(p[2] for p in P), max(p[2] for p in P)))
print("max radius from z-axis: %.4f" % max(math.hypot(p[0], p[1]) for p in P))

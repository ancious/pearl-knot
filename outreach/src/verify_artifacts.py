"""Verify the three outreach artifacts (Python standard library only).

Usage: python3 -I verify_artifacts.py input/pearl15_coords.json outreach [preview_dir]
"""
import json
import math
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pkviz as pv  # noqa: E402

src, root = sys.argv[1], sys.argv[2]
prev = sys.argv[3] if len(sys.argv) > 3 else None
D = json.load(open(src))
ok = True


def check(cond, msg):
    global ok
    print(("PASS " if cond else "FAIL ") + msg)
    ok = ok and cond


# ------------------------------------------------------------------ GIFs
for name, lo, hi in (("trefoil15_rotate.gif", 5.0, 10.0), ("why12_cannot_knot.gif", 5.0, 10.0)):
    path = os.path.join(root, "visuals", name)
    size = os.path.getsize(path)
    info = pv.read_gif_info(path)
    dur = sum(info["delays_cs"]) / 100.0
    print("%s: %d bytes, size=%s, n_frames=%d, duration=%.2f s, loop=%s, min delay=%d cs"
          % (name, size, info["size"], info["n_frames"], dur, info["loop"], min(info["delays_cs"])))
    check(size <= 15 * 1024 * 1024, name + " <= 15 MB")
    check(info["loop"], name + " loops (NETSCAPE2.0)")
    check(lo - 0.6 <= dur <= hi + 0.6, name + " duration ~5-10 s")
    check(min(info["delays_cs"]) >= 2, name + " all delays >= 2 cs (browsers clamp smaller)")
    if prev:
        cv = pv.Canvas(*info["size"])
        pal = info["palette"]
        for i, j in enumerate(info["last_frame"]):
            cv.r[i], cv.g[i], cv.b[i] = pal[3 * j], pal[3 * j + 1], pal[3 * j + 2]
        pv.write_png(os.path.join(prev, "decoded_last_" + name.replace(".gif", ".png")), cv)

# ------------------------------------------------------------------ HTML
hp = os.path.join(root, "interactive", "index.html")
html = open(hp, encoding="utf-8").read()
print("index.html: %d bytes" % len(html.encode("utf-8")))
check(html.lstrip().startswith("<!DOCTYPE html>"), "doctype present")
check(not re.search(r"""(src|href)\s*=\s*["'](?!#)""", html), "no src=/href= references (fully self-contained)")
check(not re.search(r"https?://", html), "no http(s) URLs anywhere")
check(html.count("<script") == 1 and html.count("</script>") == 1, "exactly one inline script")
js = html.split("<script>")[1].split("</script>")[0]

# embedded data == input json (exact float round trip)
m = re.search(r"var DATA = (\{.*?\});\n", js, re.S)
check(m is not None, "embedded DATA literal found")
emb = json.loads(m.group(1))
check(emb["points"] == D["points"], "embedded points identical to pearl15_coords.json (bitwise floats)")
check(emb["cyclic_edges"] == D["cyclic_edges"], "embedded cyclic edges identical")
check(emb["extra_tangencies"] == D["extra_tangencies"] and len(emb["extra_tangencies"]) == 27,
      "embedded 27 extra tangencies identical")
check(emb["crossings"] == D["under_over_crossings_zproj"], "embedded crossings identical")


# JS tokenizer: strings, comments, regex-free code; bracket balance
def tokenize(s):
    toks, i, n, line = [], 0, len(s), 1
    while i < n:
        c = s[i]
        if c == "\n":
            line += 1
            i += 1
        elif c in " \t\r":
            i += 1
        elif s.startswith("//", i):
            while i < n and s[i] != "\n":
                i += 1
        elif s.startswith("/*", i):
            j = s.index("*/", i + 2)
            line += s[i:j].count("\n")
            i = j + 2
        elif c in "\"'`":
            j = i + 1
            while s[j] != c:
                if s[j] == "\\":
                    j += 1
                if s[j] == "\n" and c != "`":
                    raise SyntaxError("unterminated string at line %d" % line)
                j += 1
            toks.append(("str", s[i:j + 1], line))
            i = j + 1
        elif c.isdigit() or (c == "." and i + 1 < n and s[i + 1].isdigit()):
            j = i
            while j < n and (s[j].isalnum() or s[j] in ".eE" or (s[j] in "+-" and s[j - 1] in "eE")):
                j += 1
            toks.append(("num", s[i:j], line))
            i = j
        elif c.isalpha() or c in "_$":
            j = i
            while j < n and (s[j].isalnum() or s[j] in "_$"):
                j += 1
            toks.append(("id", s[i:j], line))
            i = j
        else:
            for op in ("===", "!==", "&&", "||", "<=", ">=", "==", "!=", "+=", "-=", "*=", "/=", "++", "--"):
                if s.startswith(op, i):
                    toks.append(("op", op, line))
                    i += len(op)
                    break
            else:
                if c == "/" and toks and toks[-1][0] == "op" and toks[-1][1] in ("(", ",", "=", ":", "[", "!",
                                                                                   "&&", "||", "?", "{", ";"):
                    raise SyntaxError("'/' in operand position at line %d (regex literal?)" % line)
                toks.append(("op", c, line))
                i += 1
    return toks


try:
    toks = tokenize(js)
    stack, bal = [], True
    pairs = {")": "(", "]": "[", "}": "{"}
    for t, v, ln in toks:
        if v in "([{" and t == "op":
            stack.append((v, ln))
        elif v in ")]}" and t == "op":
            if not stack or stack[-1][0] != pairs[v]:
                bal = False
                print("  unbalanced", v, "at line", ln)
                break
            stack.pop()
    check(bal and not stack, "JS brackets/braces/parens balanced (%d tokens)" % len(toks))
    # every called bare function name is defined or a known builtin/method
    defined = set(v for (t, v, _), (t2, v2, _) in zip(toks, toks[1:]) if t == "id" and v == "function" and t2 == "id"
                  for v in [v2])
    defined |= set(toks[k + 1][1] for k in range(len(toks) - 1) if toks[k][1] == "var")
    builtins = {"function", "if", "for", "while", "return", "Math", "Object", "draw", "document", "window",
                "String", "Number", "parseInt", "parseFloat"}
    calls = set()
    for k in range(1, len(toks) - 1):
        t, v, _ = toks[k]
        if t == "id" and toks[k + 1][1] == "(" and toks[k - 1][1] not in (".", "function"):
            calls.add(v)
    undefined = sorted(c for c in calls if c not in defined and c not in builtins)
    check(not undefined, "all bare function calls resolve to definitions: %s" % sorted(calls & defined))
    if undefined:
        print("  undefined:", undefined)
    # element ids referenced exist in the markup
    ids = set(re.findall(r'getElementById\("([^"]+)"\)', js))
    missing = [i for i in ids if ('id="%s"' % i) not in html]
    check(not missing, "all getElementById targets exist: %s" % sorted(ids))
    check("use strict" in js, "strict mode")
except SyntaxError as e:
    check(False, "JS tokenizer: %s" % e)

# ------------------------------------------------------------------ top-view mirror render
# Re-implements the HTML z-projection logic in Python to confirm the under-edges
# that get broken and the A/B/C positions (pitch = yaw = 0 => X = x, Y = y).
if prev:
    P = D["points"]
    N = len(P)
    cx = sum(p[0] for p in P) / N
    cy = sum(p[1] for p in P) / N
    Wd = Hd = 520
    SC = Wd / 4.6
    cv = pv.Canvas(Wd, Hd, (248, 247, 244))

    def S(p):
        return (Wd / 2 + (p[0] - cx) * SC, Hd / 2 - (p[1] - cy) * SC)

    for p in P:
        q = S(p)
        cv.disk(q[0], q[1], 0.5 * SC, (226, 221, 210), 0.35)
        cv.ring(q[0], q[1], 0.5 * SC, 1, (120, 117, 110), 0.55)
    gap = max(9, 0.11 * SC)
    gaps = {}
    for c in D["under_over_crossings_zproj"]:
        gaps.setdefault(c["under"], []).append(c["s_under"])
    for e in range(N):
        a, b = S(P[e]), S(P[(e + 1) % N])
        L = math.dist(a, b)
        cuts = [0.0]
        for u in sorted(gaps.get(e, [])):
            cuts += [u - gap / L, u + gap / L]
        cuts.append(1.0)
        for k in range(0, len(cuts), 2):
            u0, u1 = cuts[k], cuts[k + 1]
            cv.line([(a[0] + (b[0] - a[0]) * u0, a[1] + (b[1] - a[1]) * u0),
                     (a[0] + (b[0] - a[0]) * u1, a[1] + (b[1] - a[1]) * u1)], max(2, 0.05 * SC), (46, 50, 58))
    for c, lab in zip(D["under_over_crossings_zproj"], "ABC"):
        o, t = c["over"], c["t_over"]
        po = [P[o][k] + t * (P[(o + 1) % N][k] - P[o][k]) for k in range(3)]
        X = S(po)
        cv.ring(X[0], X[1], gap + 4, 1.5, (52, 84, 122))
        dx, dy = X[0] - Wd / 2, X[1] - Hd / 2
        d = math.hypot(dx, dy) or 1
        bx, by = X[0] + dx / d * (gap + 22), X[1] + dy / d * (gap + 22)
        cv.disk(bx, by, 11, (252, 251, 249))
        cv.ring(bx, by, 11, 1.6, (52, 84, 122))
        cv.text(bx, by + 6, lab, 12, (52, 84, 122), weight=0.15, align="center")
    pv.write_png(os.path.join(prev, "html_topview_mirror.png"), cv)

print("ALL CHECKS PASSED" if ok else "SOME CHECKS FAILED")
sys.exit(0 if ok else 1)

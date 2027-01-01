"""Self-test for pkviz: font specimen PNG, GIF encode -> independent decode round trip."""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pkviz as pv  # noqa: E402

out = sys.argv[1]
cv = pv.Canvas(760, 300, (250, 249, 246))
y = 40
for s in ["ABCDEFGHIJKLMNOPQRSTUVWXYZ", "abcdefghijklmnopqrstuvwxyz", "0123456789 ().,:;-=<>≤→/+'!?",
          "p(trefoil) ≤ 15 pearls (Maehara–Oshiro 1999)"]:
    cv.text(20, y, s, 20, (30, 32, 36))
    y += 40
cv.text(20, y, "Why 12 pearls cannot knot", 28, (30, 32, 36), weight=0.14)
cv.shaded_ball(640, 230, 50, (228, 222, 210), outline=(90, 88, 84))
pv.write_png(os.path.join(out, "selftest_font.png"), cv)

# GIF round trip on random-ish content incl. >4096-code tables
frames = []
random.seed(1)
for f in range(3):
    c = pv.Canvas(300, 200, (255, 255, 255))
    for _ in range(40):
        c.disk(random.uniform(0, 300), random.uniform(0, 200), random.uniform(3, 30),
               (random.randint(0, 255), random.randint(0, 255), random.randint(0, 255)), 0.8)
    frames.append(c)
path = os.path.join(out, "selftest.gif")
pv.write_gif(path, frames, [50, 50, 50])
info = pv.read_gif_info(path)
print("decoded:", info["size"], info["n_frames"], info["delays_cs"], "loop", info["loop"])
# compare last composited frame against direct quantization of the last canvas
pal = info["palette"]
last = frames[-1]
bad = 0
for i in range(300 * 200):
    j = info["last_frame"][i]
    r, g, b = pal[3 * j:3 * j + 3]
    if abs(r - last.r[i]) + abs(g - last.g[i]) + abs(b - last.b[i]) > 90:
        bad += 1
print("pixels with large quantization error:", bad, "of", 300 * 200)

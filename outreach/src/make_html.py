"""Generate the interactive trefoil viewer: outreach/interactive/index.html

Single self-contained HTML file: no CDN, no external files, no build step.
The coordinates, edges, extra tangencies and crossing data are embedded
verbatim from pearl15_coords.json (json.dumps of the parsed values -> repr of
IEEE doubles, round-trip exact).

Rendering: Canvas 2D, orthographic. Balls are drawn far-to-near by centre depth;
for pairwise-disjoint equal balls this is exact visibility. Each string edge is
split at its midpoint (the tangency point); the half inside ball i is drawn
just before ball i, which is also exact. Extra-tangency segments are split the
same way. When the string or tangencies are shown, balls become translucent.

Usage: python3 -I make_html.py input/pearl15_coords.json outreach/interactive/index.html
"""
import json
import sys

src, dst = sys.argv[1], sys.argv[2]
D = json.load(open(src))
DATA = {
    "points": D["points"],
    "cyclic_edges": D["cyclic_edges"],
    "extra_tangencies": D["extra_tangencies"],
    "crossings": D["under_over_crossings_zproj"],
}

HTML = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>The fifteen-pearl trefoil &middot; Thirteen Pearls Are Necessary for a Nontrivial Knot</title>
<style>
  :root { --ink:#1e2024; --ink2:#5f6266; --line:#d2d0ca; --bg:#f8f7f4; --accent:#34547a; }
  html, body { margin:0; height:100%; background:var(--bg); color:var(--ink);
    font-family: system-ui, -apple-system, "Segoe UI", Roboto, "Helvetica Neue", Arial, sans-serif; }
  body { display:flex; flex-direction:column; }
  header { padding:14px 20px 10px; border-bottom:1px solid var(--line); }
  h1 { font-size:19px; font-weight:600; margin:0 0 4px; }
  .thm { font-size:14px; color:var(--ink2); margin:0; }
  .controls { display:flex; flex-wrap:wrap; gap:8px; padding:10px 20px; border-bottom:1px solid var(--line); align-items:center; }
  button { font:inherit; font-size:13px; padding:6px 12px; border-radius:6px; border:1px solid #a9a7a1;
    background:#fff; color:var(--ink); cursor:pointer; }
  button[aria-pressed="true"] { background:var(--ink); color:#fff; border-color:var(--ink); }
  button:focus-visible { outline:2px solid var(--accent); outline-offset:2px; }
  .hint { font-size:12px; color:var(--ink2); margin-left:auto; }
  #wrap { position:relative; flex:1; min-height:360px; }
  canvas { position:absolute; inset:0; width:100%; height:100%; touch-action:none; cursor:grab; }
  canvas.drag { cursor:grabbing; }
  #legend { position:absolute; left:16px; bottom:12px; font-size:12px; color:var(--ink2); line-height:1.5;
    background:rgba(248,247,244,0.85); padding:6px 10px; border-radius:6px; max-width:520px; }
  footer { font-size:11.5px; color:var(--ink2); padding:6px 20px 10px; border-top:1px solid var(--line); }
</style>
</head>
<body>
<header>
  <h1>The fifteen-pearl trefoil (Maehara&ndash;Oshiro)</h1>
  <p class="thm">Theorem: every necklace of at most 12 congruent, tangent, non-overlapping balls in R<sup>3</sup> has an unknotted string &mdash; so 13 &le; p(trefoil) &le; 15.</p>
</header>
<div class="controls" role="toolbar" aria-label="View options">
  <button id="bString" aria-pressed="false">Show string</button>
  <button id="bTang" aria-pressed="false">Show extra tangencies (27)</button>
  <button id="bProj" aria-pressed="false">z-projection (top view)</button>
  <button id="bReset">Reset view</button>
  <span class="hint">drag to rotate &middot; scroll / pinch to zoom</span>
</div>
<div id="wrap"><canvas id="cv" aria-label="Interactive 3D view of 15 tangent unit balls forming a trefoil"></canvas>
  <div id="legend"></div></div>
<footer>Exact coordinates (15 centres, ball diameter 1). 15 string edges and 27 further contacts, i.e. 42 unit-distance pairs; no two balls overlap. Orthographic rendering, painted far-to-near (exact for disjoint equal balls).</footer>
<script>
"use strict";
var DATA = __DATA__;
var P = DATA.points, N = P.length;
var EXTRA = DATA.extra_tangencies, CROSS = DATA.crossings;
var LABELS = ["A", "B", "C"];
var cv = document.getElementById("cv"), ctx = cv.getContext("2d");
var legend = document.getElementById("legend");
var state = { showString: false, showTang: false, proj: false };
var yaw0 = 0.35, pitch0 = -0.95;
var view = { yaw: yaw0, pitch: pitch0, zoom: 1.0 };
var saved = null;
var cx = 0, cy = 0, cz = 0;
(function () {
  for (var i = 0; i < N; i++) { cx += P[i][0]; cy += P[i][1]; cz += P[i][2]; }
  cx /= N; cy /= N; cz /= N;
})();

function lerp(a, b, t) { return [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t]; }

// camera: rotate about world z by yaw, then about screen x by pitch.
// returns [X right, Y up, depth toward viewer]
function cam(p) {
  var x = p[0] - cx, y = p[1] - cy, z = p[2] - cz;
  var c = Math.cos(view.yaw), s = Math.sin(view.yaw);
  var x1 = c * x - s * y, y1 = s * x + c * y;
  var cp = Math.cos(view.pitch), sp = Math.sin(view.pitch);
  // pitch = 0: looking straight down the -z axis (top view); pitch = -pi/2: side view
  return [x1, cp * y1 - sp * z, sp * y1 + cp * z];
}

var W = 0, H = 0, DPR = 1, SCALE = 100;
function resize() {
  var r = cv.getBoundingClientRect();
  DPR = window.devicePixelRatio || 1;
  W = r.width; H = r.height;
  cv.width = Math.round(W * DPR); cv.height = Math.round(H * DPR);
  ctx.setTransform(DPR, 0, 0, DPR, 0, 0);
  draw();
}
function scr(c) { return [W / 2 + c[0] * SCALE, H / 2 - c[1] * SCALE]; }

function ball(x, y, r, alpha) {
  // soft pearl: radial gradient body + darker rim
  var g = ctx.createRadialGradient(x - 0.38 * r, y - 0.42 * r, 0.05 * r, x, y, r);
  g.addColorStop(0.0, "rgba(255,255,255," + alpha + ")");
  g.addColorStop(0.18, "rgba(240,235,224," + alpha + ")");
  g.addColorStop(0.75, "rgba(196,190,178," + alpha + ")");
  g.addColorStop(1.0, "rgba(128,124,116," + Math.min(1, alpha + 0.15) + ")");
  ctx.beginPath(); ctx.arc(x, y, r, 0, 2 * Math.PI);
  ctx.fillStyle = g; ctx.fill();
  ctx.lineWidth = 1; ctx.strokeStyle = "rgba(95,92,86," + Math.min(1, alpha + 0.2) + ")"; ctx.stroke();
}

function seg(a, b, w, col) {
  ctx.beginPath(); ctx.moveTo(a[0], a[1]); ctx.lineTo(b[0], b[1]);
  ctx.lineWidth = w; ctx.strokeStyle = col; ctx.lineCap = "round"; ctx.stroke();
}

function badge(x, y, lab) {
  ctx.beginPath(); ctx.arc(x, y, 11, 0, 2 * Math.PI);
  ctx.fillStyle = "rgba(252,251,249,0.95)"; ctx.fill();
  ctx.lineWidth = 1.6; ctx.strokeStyle = "#34547a"; ctx.stroke();
  ctx.fillStyle = "#34547a"; ctx.font = "600 13px system-ui, sans-serif";
  ctx.textAlign = "center"; ctx.textBaseline = "middle"; ctx.fillText(lab, x, y + 0.5);
}

function crossingPoints(c) {
  var u = c.under, o = c.over;
  return { pu: lerp(P[u], P[(u + 1) % N], c.s_under), po: lerp(P[o], P[(o + 1) % N], c.t_over) };
}

function draw() {
  if (!W || !H) return;
  SCALE = Math.min(W, H) / 4.6 * view.zoom;
  ctx.clearRect(0, 0, W, H);
  var C = [], S = [], i, j, k;
  for (i = 0; i < N; i++) { C.push(cam(P[i])); S.push(scr(C[i])); }
  var R = 0.5 * SCALE;
  if (state.proj) { drawProjection(C, S, R); return; }
  var see = state.showString || state.showTang;
  var alpha = see ? 0.42 : 1.0;
  // per-ball lists of half-segments (centre -> tangency point)
  var halfT = [];
  for (i = 0; i < N; i++) halfT.push([]);
  if (state.showTang) {
    for (k = 0; k < EXTRA.length; k++) {
      var a = EXTRA[k][0], b = EXTRA[k][1];
      var m = [(S[a][0] + S[b][0]) / 2, (S[a][1] + S[b][1]) / 2];
      halfT[a].push(m); halfT[b].push(m);
    }
  }
  var order = [];
  for (i = 0; i < N; i++) order.push(i);
  order.sort(function (p, q) { return C[p][2] - C[q][2]; });   // far -> near
  var sw = Math.max(1.5, 0.045 * SCALE);
  for (k = 0; k < N; k++) {
    i = order[k];
    for (j = 0; j < halfT[i].length; j++) seg(S[i], halfT[i][j], Math.max(1, 0.014 * SCALE), "#7d8590");
    if (state.showString) {
      var nb = [(i + N - 1) % N, (i + 1) % N];
      for (j = 0; j < 2; j++) {
        var q = S[nb[j]];
        seg(S[i], [(S[i][0] + q[0]) / 2, (S[i][1] + q[1]) / 2], sw, "#2e323a");
      }
    }
    ball(S[i][0], S[i][1], R, alpha);
  }
  // crossing markers: vertical segment joining under/over strand points (same x,y)
  for (k = 0; k < CROSS.length; k++) {
    var cp = crossingPoints(CROSS[k]);
    var A = scr(cam(cp.pu)), B = scr(cam(cp.po));
    var T = scr(cam([cp.po[0], cp.po[1], cp.po[2] + 0.62]));
    ctx.setLineDash([5, 4]); seg(A, B, 2, "#34547a"); ctx.setLineDash([]);
    seg(B, T, 1.4, "rgba(52,84,122,0.9)");
    badge(T[0], T[1], LABELS[k]);
  }
  legend.innerHTML = "A, B, C: the three crossings of the projection to the xy-plane (dashed: vertical line through the under- and over-strand)." +
    (state.showTang ? "<br>Thin grey segments: the 27 extra ball&ndash;ball contacts (unit-distance pairs that are not string edges)." : "") +
    (see ? "<br>Balls drawn translucent so the segments through their centres are visible." : "");
}

// top view: orthographic projection to the xy-plane, knot diagram with broken under-strands
function drawProjection(C, S, R) {
  var i, k;
  for (i = 0; i < N; i++) {
    ctx.beginPath(); ctx.arc(S[i][0], S[i][1], R, 0, 2 * Math.PI);
    ctx.fillStyle = "rgba(226,221,210,0.35)"; ctx.fill();
    ctx.lineWidth = 1; ctx.strokeStyle = "rgba(120,117,110,0.55)"; ctx.stroke();
  }
  if (state.showTang) {
    for (k = 0; k < EXTRA.length; k++) seg(S[EXTRA[k][0]], S[EXTRA[k][1]], Math.max(1, 0.014 * SCALE), "rgba(125,133,144,0.8)");
  }
  var gapPx = Math.max(9, 0.11 * SCALE);
  var gaps = {};
  for (k = 0; k < CROSS.length; k++) { (gaps[CROSS[k].under] = gaps[CROSS[k].under] || []).push(CROSS[k].s_under); }
  var sw = Math.max(2, 0.05 * SCALE);
  for (var e = 0; e < N; e++) {
    var a = S[e], b = S[(e + 1) % N];
    var L = Math.hypot(b[0] - a[0], b[1] - a[1]);
    var cuts = [0];
    var gs = (gaps[e] || []).slice().sort(function (p, q) { return p - q; });
    for (k = 0; k < gs.length; k++) { cuts.push(gs[k] - gapPx / L); cuts.push(gs[k] + gapPx / L); }
    cuts.push(1);
    for (k = 0; k < cuts.length; k += 2) {
      var u0 = cuts[k], u1 = cuts[k + 1];
      seg([a[0] + (b[0] - a[0]) * u0, a[1] + (b[1] - a[1]) * u0], [a[0] + (b[0] - a[0]) * u1, a[1] + (b[1] - a[1]) * u1], sw, "#2e323a");
    }
  }
  for (i = 0; i < N; i++) {
    ctx.beginPath(); ctx.arc(S[i][0], S[i][1], Math.max(2.5, 0.04 * SCALE), 0, 2 * Math.PI);
    ctx.fillStyle = "#2e323a"; ctx.fill();
  }
  for (k = 0; k < CROSS.length; k++) {
    var cp = crossingPoints(CROSS[k]);
    var X = scr(cam(cp.po));
    ctx.beginPath(); ctx.arc(X[0], X[1], gapPx + 4, 0, 2 * Math.PI);
    ctx.lineWidth = 1.5; ctx.strokeStyle = "rgba(52,84,122,0.9)"; ctx.stroke();
    // badge pushed outward from the centre of the picture
    var dx = X[0] - W / 2, dy = X[1] - H / 2, d = Math.hypot(dx, dy) || 1;
    var off = gapPx + 22;
    badge(X[0] + dx / d * off, X[1] + dy / d * off, LABELS[k]);
  }
  legend.innerHTML = "Top view (orthographic projection to the xy-plane). The string is broken where it passes <i>under</i>; " +
    "A, B, C are the three crossings: edge 0 under edge 7, edge 5 under edge 12, edge 10 under edge 2 (edge i joins centre i to centre i+1). " +
    "Faint discs: the 15 balls seen from above.";
}

// ---------------------------------------------------------------- interaction
var drag = null, pointers = {}, pinch0 = null;
cv.addEventListener("pointerdown", function (ev) {
  cv.setPointerCapture(ev.pointerId);
  pointers[ev.pointerId] = [ev.clientX, ev.clientY];
  var ids = Object.keys(pointers);
  if (ids.length === 1) { drag = [ev.clientX, ev.clientY]; cv.classList.add("drag"); }
  if (ids.length === 2) {
    var a = pointers[ids[0]], b = pointers[ids[1]];
    pinch0 = { d: Math.hypot(a[0] - b[0], a[1] - b[1]), z: view.zoom }; drag = null;
  }
});
cv.addEventListener("pointermove", function (ev) {
  if (!(ev.pointerId in pointers)) return;
  pointers[ev.pointerId] = [ev.clientX, ev.clientY];
  var ids = Object.keys(pointers);
  if (pinch0 && ids.length === 2) {
    var a = pointers[ids[0]], b = pointers[ids[1]];
    var d = Math.hypot(a[0] - b[0], a[1] - b[1]);
    view.zoom = Math.min(4, Math.max(0.4, pinch0.z * d / Math.max(1, pinch0.d)));
    draw(); return;
  }
  if (!drag || state.proj) return;
  view.yaw += (ev.clientX - drag[0]) * 0.008;
  view.pitch = Math.max(-Math.PI / 2, Math.min(Math.PI / 2, view.pitch + (ev.clientY - drag[1]) * 0.008));
  drag = [ev.clientX, ev.clientY];
  draw();
});
function endPointer(ev) {
  delete pointers[ev.pointerId];
  if (Object.keys(pointers).length < 2) pinch0 = null;
  if (Object.keys(pointers).length === 0) { drag = null; cv.classList.remove("drag"); }
}
cv.addEventListener("pointerup", endPointer);
cv.addEventListener("pointercancel", endPointer);
cv.addEventListener("wheel", function (ev) {
  ev.preventDefault();
  view.zoom = Math.min(4, Math.max(0.4, view.zoom * Math.exp(-ev.deltaY * 0.0015)));
  draw();
}, { passive: false });

function toggle(btn, key) {
  btn.addEventListener("click", function () {
    state[key] = !state[key];
    btn.setAttribute("aria-pressed", state[key] ? "true" : "false");
    if (key === "proj") {
      if (state.proj) { saved = { yaw: view.yaw, pitch: view.pitch }; view.yaw = 0; view.pitch = 0; }
      else if (saved) { view.yaw = saved.yaw; view.pitch = saved.pitch; }
    }
    draw();
  });
}
toggle(document.getElementById("bString"), "showString");
toggle(document.getElementById("bTang"), "showTang");
toggle(document.getElementById("bProj"), "proj");
document.getElementById("bReset").addEventListener("click", function () {
  view.yaw = state.proj ? 0 : yaw0; view.pitch = state.proj ? 0 : pitch0; view.zoom = 1; draw();
});
window.addEventListener("resize", resize);
resize();
</script>
</body>
</html>
"""

out = HTML.replace("__DATA__", json.dumps(DATA, separators=(",", ":")))
import os  # noqa: E402

os.makedirs(os.path.dirname(dst) or ".", exist_ok=True)
with open(dst, "w", encoding="utf-8") as f:
    f.write(out)
print("wrote", dst, len(out.encode("utf-8")), "bytes")

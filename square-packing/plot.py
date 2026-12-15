"""Render three of the checked configurations as a standalone SVG."""
import csv
from math import sin, cos, pi, degrees
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sets = {11: [], 40: [], 84: []}
with (ROOT / "submission.csv").open(newline="") as source:
    for row in csv.DictReader(source):
        n = int(row["n"])
        if n in sets:
            sets[n].append(tuple(float(row[k]) for k in ("x", "y", "angle")))

svg = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1080 395" width="1080" height="395">',
       '<title>Arrangements of 11, 40, and 84 unit squares</title>',
       '<rect width="1080" height="395" rx="14" fill="#101e29"/>']
for col, (n, squares) in enumerate(sets.items()):
    points = []
    for x, y, a in squares:
        c, s = cos(a)/2, sin(a)/2
        points.append([(x+i*c-j*s, y+i*s+j*c) for i, j in ((-1,-1), (1,-1), (1,1), (-1,1))])
    dx, dy = zip(*(p for corners in points for p in corners))
    length = max(max(dx)-min(dx), max(dy)-min(dy))
    mid = col*360+180
    scale = 282/length
    ox = mid - (min(dx)+max(dx))*scale/2
    oy = 172 + (min(dy)+max(dy))*scale/2
    svg.append(f'<rect x="{mid-141}" y="31" width="282" height="282" fill="#203849" stroke="#9ab2be"/>')
    for (_, _, a), corners in zip(squares, points):
        angle = min(a % (pi/2), -a % (pi/2))
        color = "#e9eddf" if angle < .005 else "#f3ae54" if degrees(angle) > 35 else "#4fc6b9"
        coords = " ".join(f"{ox+scale*x:.3f},{oy-scale*y:.3f}" for x, y in corners)
        svg.append(f'<polygon points="{coords}" fill="{color}" stroke="#101e29" stroke-width="1.7"/>')
    svg.append(f'<text x="{mid}" y="353" font-family="monospace" font-size="19" text-anchor="middle" fill="#e2f0f5">n = {n}  ·  L = {length:.5f}</text>')
svg.append('</svg>')
(ROOT / "layouts.svg").write_text("\n".join(svg)+"\n")

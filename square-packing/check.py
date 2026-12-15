"""Independent double-precision check of the unit-square coordinates."""
from collections import defaultdict
import csv
from itertools import groupby
import json
from math import ceil, cos, floor, fsum, isfinite, sin, sqrt
from pathlib import Path

BASE = Path(__file__).resolve().parent
TOL = 1e-10


def check_layout(n, rows):
    # If two unit squares intersect, their centers are within sqrt(2).
    # Cells of width 2 put every such pair in the same or adjacent cells.
    cells = defaultdict(list)
    seen = set()
    lx = ly = float("inf")
    hx = hy = -float("inf")
    for row in rows:
        i = int(row['square_id'])
        if i in seen or not 0 <= i < n:
            raise ValueError(f"Bad square ID {i} for n={n}")
        seen.add(i)
        x, y, a = (float(row[key]) for key in ('x', 'y', 'angle'))
        if not all(map(isfinite, (x, y, a))):
            raise ValueError("Nonfinite coordinate")
        c, s = cos(a), sin(a)
        half = (abs(c) + abs(s)) / 2
        lx, ly = min(lx, x-half), min(ly, y-half)
        hx, hy = max(hx, x+half), max(hy, y+half)
        bx, by = floor(x/2), floor(y/2)
        for u in (bx-1, bx, bx+1):
            for v in (by-1, by, by+1):
                for X, Y, C, S, j in cells.get((u, v), ()):
                    dx, dy = x-X, y-Y
                    if dx*dx + dy*dy > 2:
                        continue
                    # Separating-axis test on the two axes of each square.
                    span = (1 + abs(c*C+s*S) + abs(c*S-s*C)) / 2
                    gap = max(abs(dx*c+dy*s), abs(dx*s-dy*c),
                              abs(dx*C+dy*S), abs(dx*S-dy*C)) - span
                    if gap < -TOL:
                        raise ValueError(f"Overlap at n={n}, pair {i}, {j}, gap {gap}")
        cells[bx, by].append((x, y, c, s, i))
    if len(seen) != n:
        raise ValueError(f"Wrong square count for n={n}")
    return max(hx-lx, hy-ly)


def main():
    with (BASE / "per-puzzle-results.csv").open(newline="") as f:
        lengths = {int(r['n']): float(r['L']) for r in csv.DictReader(f)}
    checked = {}
    with (BASE / "submission.csv").open(newline="") as f:
        for n, rows in groupby(csv.DictReader(f), key=lambda r: int(r['n'])):
            length = check_layout(n, rows)
            if n in checked or abs(length-lengths[n]) > TOL:
                raise ValueError(f"Duplicate or inconsistent bounding side for n={n}")
            checked[n] = length
    if set(checked) != {n for n in lengths if lengths[n] > 0}:
        raise ValueError("Puzzle coverage changed")
    score = fsum(checked.get(n, ceil(sqrt(n))) / sqrt(n) - 1 for n in range(1, 1001))
    report = json.loads((BASE / "verification.json").read_text())
    if (len(checked) != report['verified_submitted_puzzles'] or
            sum(checked) != report['unit_squares'] or abs(score-report['new_score']) > TOL):
        raise ValueError("Aggregate mismatch")
    print(f"Checked {sum(checked):,} squares in {len(checked)} layouts, score {score:.12f}")


if __name__ == "__main__":
    main()

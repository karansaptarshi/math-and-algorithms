# Unit squares in a square

![Layouts for 11, 40 and 84 unit squares](layouts.svg)

The task is to minimize the enclosing side length of a collection of rotated unit squares. The [coordinate file](submission.csv) gives each center and angle in radians. The [original results](README.txt) compare the measured lengths with an earlier run and a stronger public baseline.

Run these commands in this directory with Python 3.11.

```sh
python3 -B check.py
python3 -B plot.py
```

The checker bins centers into cells of width two. Only adjacent cells can contain intersecting squares. For each nearby pair it tests separation along both axes of both squares. It compares the resulting bounding lengths with the [recorded values](per-puzzle-results.csv) and uses the default grid for the other 544 puzzles. The independent calculation uses double precision with a tolerance of 1e−10. The original contest metric used additional precision checks.

The plotting script produces the figure directly from the coordinates. Near-axis squares appear in ivory. Gold marks angles over 35 degrees from the nearest coordinate axis, and teal marks intermediate angles.

## Search code

The C++17 sources cover [tilted strips](search/search.cpp), [mixed layouts](search/blend.cpp) and [pinwheel layouts](search/lanes/pinwheel.cpp). They are individual search components. The coordinate file preserves the final selection, including subsequent refinements. The upstream competition service and historical search caches are outside this repository.

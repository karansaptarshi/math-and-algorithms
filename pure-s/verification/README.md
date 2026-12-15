# Technical checks for the two pure S results

These files accompany Pure-S.pdf. AI generated the arguments, programs and Lean sources. They are provided to make specific statements testable. They do not settle which notions of universality the prize committee will accept.

## Formal checks

Run `bash Lean/check.sh` with Lean 4.36.0 available on PATH. Only the standard distribution is needed. The script uses a fresh build directory and treats warnings as errors. See Lean/check.log for the recorded run.

* Part I uses Blind.lean, Prefix.lean and Order.lean. The proofs cover the designated reductions, the endpoint conditions on their signals, and the time ordering of successful reports. The full raw scan, shortlex enumeration and complexity claims are mathematical arguments in the paper.
* Part II uses SingleCounter.lean, TwoReads.lean, Cut.lean and Balance.lean. The additional results concern the one-read and two-read endpoint equivalences, the path abstraction for leaf splitting and the counter recognizing a hidden subtree. The full reduction to a vector addition system and the external reachability theorem are outside this Lean development.

## Reproduction tests

Use Python 3.11 without optimization in Examples. The snapshot checks include a large literal tree stream and may take several minutes.

~~~sh
python3 -B tests.py
python3 -B chronicle.py
python3 -B split.py
python3 -B test_cut.py
~~~

Compare against checks.log, chronicle.log, split.log and tests.log respectively. The last script compares a direct simulation with the abstract counter semantics in 140 cases, covering 85,073 distinct history/target pairs counted separately by case. It also tests the construction for a single zero-test transition.

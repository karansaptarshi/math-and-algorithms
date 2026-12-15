Correctly rounded binary32 sigmoid, tanh and exp
23 November 2026

entry.c computes all three functions with C11 integer arithmetic on IEEE 754 bit patterns. For five sign/function branches it centers a cubic polynomial in the output's binary representation. Inputs near a rounding decision go through the compact implementation. compact/entry.c uses 439 dyadic Chebyshev panels and 589 single-ULP corrections discovered by an exhaustive scan (516 sigmoid, 6 tanh and 67 exp).

Each source passed a full macOS undefined-behavior-instrumented check against 4,096 reference SHA-256 digests per function. Each digest covers 1,048,576 consecutive inputs, for a total of 12,884,901,888 outputs per implementation.

Sources passing the separate full Linux check: entry.c, compact/entry.c. Each corresponding transcript contains the source hash and complete results of the organizer's check.c under Debian GNU GCC on Arm64 with AddressSanitizer and UndefinedBehaviorSanitizer. Exhaustive tests of the compiled target objects and official adjudication are outstanding. The compiled objects for entry.c passed complete digest blocks on each target. Counts of verified function outputs by target are {'rv32im': 301989888, 'thumbv6m': 301989888, 'thumbv7em': 301989888}. The compact version also includes partial target-object checks.

Source SHA-256
    entry.c          6ded69fd11c6725a1dc3c0dd7a8ee1c5969d8f19f64ef16160497cbeb236c934
    compact/entry.c  d2f37477eb8de6017a9f3fe7a7cc96c56149c2f47ddb1890c7e6131ef2fe89c3

Local emulator scores, lower is better. The first two targets have leaderboards.
    seed       RV32IM   Cortex-M0+   Cortex-M4
    15485863   117.327   334.698   95.514
    32452843   117.891   334.350   95.758

At seed 15485863 the compact version scored 164.799 on RV32IM. Each target/seed tested 98,304 stratified inputs and scored 12,900 inputs. Measurements, stack and object-size results are in verification/. The RV32IM champion reported 30.3 on the organizer's seed. A challenger must score at most 97 percent of the champion on a fresh shared seed. This research has earned no payment and no entry was filed.

Reproduce the sources using Python with mpmath and numpy. From generator/ run

    python gen_v4.py --exceptions corrections.json --out v4
    python gen_fast_independent.py rebuilt --size 5 --guard-window 4

Compare v4.c with ../compact/entry.c and rebuilt.c with ../entry.c. To recheck the entry, use the official miner kit with its pinned toolchain, for example

    .venv/bin/python -m eik check /path/to/entry.c
    .venv/bin/python -m eik evaluate /path/to/entry.c
    .venv/bin/python -m eik fullcheck /path/to/entry.c --function sigmoid

Repeat fullcheck with tanh and exp. Reference digest files and upstream licenses are included.

Official kit, rules and champion measurement
https://github.com/conjectures-io/exact-integer-kernels-miner
https://conjectures.io/competitions/exact-integer-kernels
https://conjectures.io/competitions/exact-integer-kernels/submissions/45

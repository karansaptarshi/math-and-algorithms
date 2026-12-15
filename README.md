# Mathematics & Algorithms

**Lean-verified counterexamples shatter three conjectured Reed–Solomon bounds. 25 million Collatz game positions solved. 25.77 billion numerical outputs checked with zero mismatched blocks.**

[Read the proofs](coding-theory/counterexamples/Counterexamples-review.pdf) · [Inspect the numbers](checks/README.md) · [Run the checks](#reproduce-the-results)

## A counterexample 14.58× the conjectured limit

The proposed KoalaBear bound put the ceiling at **274,980,728,111,395,087** bad slopes. [The Lean proof](coding-theory/counterexamples/Koala.lean#L60) puts the floor at **4,009,245,024,241,067,461**, even with an extra **2,159 positions** required to agree.

A [bad slope](coding-theory/counterexamples/ReedSolomonMCA.lean#L37) is a value of `z` for which a mixture `f + z·g` fits a low-degree polynomial on enough positions, even though the two original words cannot both fit low-degree polynomials on those same positions.

The proofs use finite-field structure to count over **four quintillion** slopes without enumerating them. All three results below address [Conjecture 5.1 as stated in November 2026](coding-theory/counterexamples/README.md), at code length 2,097,152 and dimension 1,048,576.

| Proposed bound | Conjectured cap | Proven lower bound | Ratio |
|:--|--:|--:|--:|
| [KoalaBear · bad slopes](coding-theory/counterexamples/Koala.lean#L122) | 274,980,728,111,395,087 | **4,009,245,024,241,067,461** | **14.58×** |
| [Mersenne–31 · bad slopes](coding-theory/counterexamples/Mersenne.lean) | 16,777,215 | **51,079,032** | **3.04×** |
| [Mersenne–31 · list size](coding-theory/counterexamples/Mersenne.lean) | 16,777,215 | **27,185,618** | **1.62×** |

The two Mersenne–31 results use a projected evaluation domain. The fourth inequality, for KoalaBear list size, remains open here. The [nine-page paper](coding-theory/counterexamples/Counterexamples-review.pdf) explains the domain choices and prior constructions. The [Lean transcript](coding-theory/counterexamples/replay.log) records all 19 modules.

## Every possible 32-bit input. Twice.

Two [integer-only C implementations](binary32/README.txt) compute sigmoid, tanh and exp on IEEE 754 binary32 bit patterns. The exhaustive host test ran **all 4,294,967,296 inputs** through every function in both implementations, including signed zeros, subnormals, infinities and NaNs.

**2 implementations × 3 functions × 2³² inputs = 25,769,803,776 outputs.** All **24,576** SHA-256 blocks matched the reference digests. [Read the checker](binary32/check.py) or [inspect the complete run](checks/binary32.log).

## Past one trillion and back to 1 in at most 148 moves

In Althöfer’s alternating Collatz game, each player chooses the odd part of either 3n − 1 or 3n + 1. The first player to reach 1 wins.

The [C++ solver](collatz-game/retrograde.cpp) and [extension search](collatz-game/extend.cpp) settle **every odd starting position through 50,000,001**. Some strategies pass through numbers as large as **1,072,045,451,341**. Even so, the longest certified strategy needs at most **148 moves**.

A [separate verifier](collatz-game/audit.cpp) checked **86,424,490** nonterminal witnesses by recomputing legal moves and confirming that the ranks decrease. The result covers a finite range of the [two-player game](collatz-game/READ-ME.txt). The all-starts question remains open.

## How tightly can 245,440 squares fit?

![Three computed packings of 11, 40 and 84 unit squares. The outer boxes are scaled to the same display size.](square-packing/layouts.svg)

The [geometry search](square-packing/README.md) improved **381** layouts over its first run. The final collection packs **245,440 unit squares** across **456 layouts**. In the middle example, a diamond of 16 tilted squares fits between four grid-aligned corners. The enclosing square has side length 6.82843, beating the obvious 7 × 7 grid.

The [independent checker](square-packing/check.py) tests for overlaps and reconstructs every bounding box from the [coordinates](square-packing/submission.csv). The [scorecard](square-packing/verification.json) includes the stronger public baseline.

## Four more projects at the limits of computation

| Project | What makes it interesting |
|:--|:--|
| [Reed–Solomon at rate 1/16](coding-theory/rate-16/Threshold.pdf) | **One extra error flips the answer.** Lean proves a cutoff of **21,847** errors for a [restricted class](coding-theory/rate-16/proof/Decision.lean). At 21,848, [65,547 bad slopes](coding-theory/rate-16/proof/Example.log) exceed the budget of 65,545. The unrestricted upper bound still depends on an [algebraic hypothesis](coding-theory/rate-16/proof/Bridge.lean). |
| [Computation with the S combinator](pure-s/Pure-S.pdf) | A single rewrite rule, a fixed schedule and an external reader. The [literal simulation](pure-s/verification/Examples/chronicle.log) checked 300 snapshots and reached **6,854,897 symbols** after 9,814 steps. [23 Lean modules](pure-s/verification/) verify selected reduction and observation properties. The interpretation of universality depends on what the reader may do. |
| [Exact GPU polynomial multiplication](polynomial-products/READ-ME.txt) | With **1,747-bit coefficients**, the [Metal kernels](polynomial-products/rns.metal) split each product across 114 primes. [All 8,388,608 coefficients](polynomial-products/fused-full.log) from 128 random products matched the CPU reference. The GPU took **23.01 seconds** of command-buffer time, excluding setup and verification. |
| [Hankel determinants](hankel/proof.txt) | How far can you go without finding an odd determinant? The note proposes uniform bounds for every row and column of Shallit’s array. [Gaussian elimination](hankel/proof_check.py) and [Berlekamp–Massey](hankel/crosscheck.py) independently check **98,343 finite windows**. The induction is in the paper. |

## Reproduce the results

**57 Lean modules** compiled in fresh build directories with warnings treated as errors. The [verification record](checks/README.md) links all three transcripts, the 147 printed axiom reports and the exact toolchain.

Start with Python 3.11 and the standard library. The binary32 checks also require a C compiler and a little-endian host.

```sh
python3 -B verify.py                   # Finite math checks and square geometry
python3 -B binary32/check.py           # Sample eight blocks per function
python3 -B binary32/check.py --full    # All 25,769,803,776 outputs
```

For the full formal replay, use Lean 4.36.0 and a [built mathlib checkout](checks/README.md#lean).

```sh
python3 -B verify.py --lean /path/to/mathlib4
```

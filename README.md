# Mathematics and algorithms

Eight projects in coding theory, computation, discrete mathematics and numerical algorithms. Start with the [Reed–Solomon counterexamples](coding-theory/counterexamples/Counterexamples-review.pdf) for a formal result or the [binary32 checker](binary32/check.py) for an exhaustive experiment.

![Three arrangements of 11, 40 and 84 unit squares from the coordinate search. Colors show the orientation of each square.](square-packing/layouts.svg)

The [packing search](square-packing/) fits rotated unit squares between grid-aligned ones. Each panel shows an actual layout. The outer squares are drawn at the same display size, and **L** gives their side lengths in units of one small square.

## Formal mathematics

| Project | Result and scope | Evidence |
| --- | --- | --- |
| [Reed–Solomon counterexamples](coding-theory/counterexamples/) | Three explicit violations of proposed bounds at length 2,097,152. The fourth inequality, for KoalaBear lists, remains open in this work. | [19 Lean files](coding-theory/counterexamples/replay.log) · [Integer cross-checks](coding-theory/counterexamples/compare.py) |
| [Agreement at rate 1/16](coding-theory/rate-16/Threshold.pdf) | At length 32,768, the construction gives 65,547 bad slopes at 21,848 errors against a budget of 65,545. Lean proves the cutoff of 21,847 for a restricted class. The general upper bound depends on the algebraic decomposition in the paper. | [Restricted theorem](coding-theory/rate-16/proof/Decision.lean) · [General hypothesis](coding-theory/rate-16/proof/Bridge.lean) · [15 Lean files](coding-theory/rate-16/proof/replay.log) |
| [Pure S combinator](pure-s/Pure-S.pdf) | A proposed computation model with a fixed reduction schedule and external reader. The formal proofs cover specific reductions, ordering and observation properties. The reader's role matters to the interpretation of universality. | [23 Lean files](pure-s/verification/Lean/check.log) · [Scope and simulations](pure-s/verification/) |

## Algorithms and finite certificates

| Project | How to check it |
| --- | --- |
| [Hankel determinants](hankel/proof.txt) | The note proposes bounds for finding odd determinants in every row and column of a substitution sequence. [Two algorithms](hankel/) check 98,343 finite windows. The induction is in the note. |
| [Alternating Collatz game](collatz-game/READ-ME.txt) | An [independent forward checker](collatz-game/audit.cpp) verified 86,424,490 nonterminal witnesses covering every positive odd start through 50,000,001. The all-starts question remains open. |
| [Binary32 elementary functions](binary32/README.txt) | Two integer-only C implementations of sigmoid, tanh and exp. Each matched the [reference digests](binary32/upstream/) for all 2³² input patterns per function in a [host build](checks/binary32.log). |
| [Exact polynomial products](polynomial-products/READ-ME.txt) | The [Metal implementation](polynomial-products/rns.metal) uses number-theoretic transforms and Chinese remaindering. The [large test](polynomial-products/fused-full.log) compares 8,388,608 coefficients against the CPU reference. |
| [Square packing](square-packing/README.md) | A [geometric check](square-packing/check.py) covers 245,440 unit squares in 456 arrangements. It reproduces the measured side lengths and aggregate score. Optimality is open. |

## Run the checks

From the repository root, use Python 3.11 with assertions enabled. The first command uses the standard library. The second also needs a C compiler on a little-endian machine.

```sh
python3 -B verify.py
python3 -B binary32/check.py
```

For longer runs, see the [verification record](checks/README.md). It covers the Lean toolchain, simulations, exhaustive binary32 check, C++ certificate audit and Metal test.

## Research status

Karan Saptarshi initiated this work. AI generated mathematical arguments, code and drafts. The manuscripts await independent human review. A successful Lean build checks the stated propositions under their hypotheses. It leaves novelty and correspondence with external problem statements to readers. Project notes and third-party license files retain their original scope and attribution.

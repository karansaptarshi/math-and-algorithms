# A Reed–Solomon counterexample at 14.58× the conjectured limit

**One pair of corrupted messages can hide errors in more than four quintillion ways.** A conjecture in coding theory put the ceiling for this case at roughly 275 quadrillion. A [proof checked by Lean 4](coding-theory/counterexamples/Koala.lean#L60) shows that a single pair exceeds that ceiling even when the test requires agreement at **2,159 extra positions**.

At a billion checks per second, testing that many combinations one by one would take **over 127 years**. The proof counts whole families of polynomials at once and shows how each member gives a different way to hide the errors.

[Read the mathematical proof](coding-theory/counterexamples/Counterexamples-review.pdf) · [Inspect the formal disproof](coding-theory/counterexamples/Koala.lean#L144) · [Explore the other seven projects](#seven-more-projects)

## 1. When errors cancel

Reed–Solomon codes protect a message by turning it into a polynomial and recording its values at many points. Those extra values let a decoder recover the message even if some entries are corrupted.

The surprise comes when you combine two damaged messages. Imagine a tiny code where the values at positions 0, 1 and 2 must lie on a straight line.

| Values at each position | 0 | 1 | 2 | Fits a line? |
|:--|--:|--:|--:|:--|
| First received word | 0 | 0 | 1 | No |
| Second received word | 0 | 1 | 1 | No |
| Sum | 0 | 1 | 2 | **Yes** |

Extend each line from its first two points. At position 2, the first word is one too high and the second is one too low. Their errors cancel in the sum.

Now multiply the second word by a number before adding it to the first. The table uses a weight of 1. **How many different weights can make the combination pass when the original pair fails on those same positions?**

Each such weight is called a *bad slope*. In the full problem, the weights come from a finite field, and a polynomial only needs to fit enough positions to meet a specified threshold. The positions can change with the weight. The two messages stay fixed across all four quintillion choices.

### Three counterexamples at block length 2²¹

At dimension $k=2^{20}$ and length $n=2^{21}$, the proofs refute **three of the four inequalities** in the [November 2026 formulation of Chojecki’s Conjecture 5.1](coding-theory/counterexamples/README.md). Two inequalities limit the number of bad slopes. The third limits how many different messages can explain the same corrupted data. In all three cases the construction beats the proposed cap while matching more positions than required.

| Field and quantity | Required agreement | Achieved agreement | Conjectured cap | Certified lower bound | Factor |
|:--|--:|--:|--:|--:|--:|
| [KoalaBear · bad slopes](coding-theory/counterexamples/Koala.lean#L60) | 1,116,048 | 1,118,207 | 274,980,728,111,395,087 | **4,009,245,024,241,067,461** | **14.58×** |
| [Mersenne–31 · bad slopes](coding-theory/counterexamples/Mersenne.lean#L44) | 1,116,024 | 1,116,160 | 16,777,215 | **51,079,032** | **3.04×** |
| [Mersenne–31 · list size](coding-theory/counterexamples/Mersenne.lean#L104) | 1,116,023 | 1,116,159 | 16,777,215 | **27,185,618** | **1.62×** |

For received words $f,g$ on an evaluation domain $D$, a slope $z$ is [bad](coding-theory/counterexamples/ReedSolomonMCA.lean#L37) if $f+zg$ agrees with a polynomial of degree below $k$ on a set $S\subseteq D$ of at least the required size, while $f$ and $g$ cannot both be fit by such polynomials on **that same set**. The requirement that one pair work for every certified slope is central to mutual correlated agreement.

<details>
<summary><strong>Proof construction · How to count four quintillion slopes over KoalaBear</strong></summary>

Set $p=2^{31}-2^{24}+1$ and work over $\mathbb{F}_{p^6}$. The [construction](coding-theory/counterexamples/Counterexamples-review.pdf) specializes the previously published quotient-pencil method described in the [prior-work notes](coding-theory/counterexamples/README.md). Its key step turns a count of polynomial root sets into a count of distinct field elements.

1. **Quotient the domain.** On the subgroup of $2^{21}$ roots of unity, $x\mapsto x^{4096}$ gives [512 fibers of size 4,096](coding-theory/counterexamples/FieldFibers.lean).
2. **Force coefficient agreement.** For each 272-element subset of the 511 nonidentity images, form its monic vanishing polynomial. Group them by the coefficients of degrees 258 through 271 and by the product of their roots. The largest group has size at least

$L=\left\lceil\frac{\binom{511}{272}}{512\cdot p^{14}}\right\rceil=4{,}009{,}245{,}024{,}241{,}067{,}461.$

3. **Separate the slopes.** Fix one polynomial $C$ in the group. For every member $V$, form $P(Y)=(C(Y)-V(Y))/Y$. The common root product makes this division exact. The resulting polynomials have degree at most 256. Since $512+256L^2 \lt p^6$, [one evaluation point](coding-theory/counterexamples/OrbitSep.lean) outside the collision sets separates all $L$ polynomials.
4. **Lift the witnesses.** Each witness uses 272 full fibers and 4,095 common points from the remaining distinguished fiber. The [lift](coding-theory/counterexamples/FixedCore.lean) gives $273\cdot4096-1=1{,}118{,}207$ agreements while preserving the degree bound.

The [concrete Lean theorem](coding-theory/counterexamples/Koala.lean#L144) instantiates the field, proves the domain cardinality and computes the budget $\lfloor p^6/2^{128}\rfloor$. The bound fails at every integer error radius of **978,945 or greater**.

<details>
<summary>Inspect the Lean 4 theorem and reproduce the integer comparison</summary>

The statement below is from [`MCA.Orbit.koala_explicit`](coding-theory/counterexamples/Koala.lean#L144). Here `GF` abbreviates `GaloisField p 6`.

```lean
theorem koala_explicit :
    let D := nthRootsFinset 2097152 (1:GF)
    D.card = 2097152 ∧ Fintype.card GF / 2^128 = 274980728111395087 ∧
    ¬ Within 1048576 (D.card - 1116048) D 274980728111395087 ∧
    ∀ r ≥ 978945, ¬ BelowTarget 1048576 r D := by
  apply koala_contradiction
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card p 6 (by decide)
```

The following calculation uses exact integers. The final line rounds the ratio for display.

```python
from math import comb

p = 2**31 - 2**24 + 1
denominator = 512 * p**14
lower = (comb(511, 272) + denominator - 1) // denominator
budget = p**6 // 2**128
assert 512 + 256 * lower**2 < p**6
assert lower > budget
print(f"{lower:,} / {budget:,} = {lower / budget:.2f}×")
```

[Full derivation](coding-theory/counterexamples/Counterexamples-review.tex) · [Independent arithmetic checks](coding-theory/counterexamples/check_koala.py) · [Lean axiom reports](coding-theory/counterexamples/replay.log)

</details>

</details>

<details>
<summary><strong>Proof construction · Two Mersenne–31 counterexamples from one list</strong></summary>

Over the quartic extension of $`\mathbb{F}_{2^{31}-1}`$, take a coset of the subgroup of order $2^{21}$ inside the norm-one group. Project it by $\chi(v)=(v+v^{-1})/2$. The [Chebyshev identity](coding-theory/counterexamples/FoldGeometry.lean) $`T_{2048}(\chi(v))=\chi(v^{2048})`$ partitions this domain into 1,024 fibers of size 2,048.

Quadratic-character restrictions at $+1$ and $-1$ sharpen the [count of polynomials in one list](coding-theory/counterexamples/FoldCount.lean). A single list in dimension $k+1$ then yields [two lower bounds](coding-theory/counterexamples/FoldConvert.lean). Evaluation outside the domain separates 51,079,032 slopes. Shortening at a frequently matched coordinate leaves at least 27,185,618 messages at every positive interleaving depth.

These two results concern a projected domain and a $2^{-100}$ target.

</details>

The KoalaBear list-size inequality and the exact thresholds for the three counterexamples remain open in this work.

## Seven more projects

The next result pinpoints how a single additional error can break a decoding guarantee. The remaining projects tackle a similar question in other settings. How do you catch a rounding error that affects just one input in four billion, or certify a winning strategy against every move an opponent could make?

| Project | What the work establishes |
|:--|:--|
| [2. Decoding thresholds](#2-when-one-more-error-changes-the-answer) | The exact point where one extra error breaks a guarantee for a specific family of inputs. |
| [3. Floating-point arithmetic](#3-every-possible-32-bit-input) | **25.77 billion outputs** checked across every possible 32-bit input, with all reference digests matching. |
| [4. GPU computing](#4-exact-arithmetic-on-a-laptop-gpu) | **8,388,608 exact matches** against a CPU reference for polynomial products with 1,747-bit coefficients. |
| [5. Game theory](#5-solving-25-million-game-positions) | A certified winner for **25,000,001 starting positions**, even against perfect opposition. |
| [6. Foundations of computation](#6-computation-with-a-single-rewrite-rule) | A model of computation using one rewrite rule and an external reader, with selected properties proved in Lean. |
| [7. Infinite sequences](#7-finding-patterns-in-an-infinite-sequence) | Two algorithms checked **98,343 windows** of a sequence to test how long its digits stay predictable. |
| [8. Geometric optimization](#8-fitting-245440-squares) | **456 verified layouts** and a tighter fit in 381 cases compared with the first search. |

[Run the checks](#reproduction) · [Read the verification record](checks/README.md)

### 2. When one more error changes the answer

How much damage can a message sustain before too many combinations of corrupted data pass the test? For a particular family of messages with **32,768 positions**, the proof pins down the answer to a single error. The guarantee holds through **21,847 errors**. At **21,848**, a concrete example breaks it.

For $n=32768$, $k=2048$ and $q=65537^9$, the code rate is 1/16. The 128-bit target allows at most **65,545 bad slopes**. The [explicit example](coding-theory/rate-16/proof/Example.py) produces two more than that limit.

| Error radius | Result | Scope |
|--:|:--|:--|
| 20,480 | [61,443 distinct slopes](coding-theory/rate-16/proof/Boundary.log), versus 40,962 from the shifted construction | Explicit field enumeration |
| 21,847 | [Last safe integer radius](coding-theory/rate-16/proof/Decision.lean#L19) | Lean theorem for the [triangle class](coding-theory/rate-16/proof/Triangle.lean), with three noncollinear polynomial pairs each matching jointly on at least 10,696 sites |
| 21,848 | [65,547 distinct slopes](coding-theory/rate-16/proof/Example.log), two over budget | [Unconditional failure](coding-theory/rate-16/proof/Endpoint.lean) |

The [paper](coding-theory/rate-16/Threshold.pdf) proposes a general upper bound using first derivatives and resultant multiplicities. [`Interval.from_algebra`](coding-theory/rate-16/proof/Bridge.lean#L42) derives the exact maximum of 65,544 at radius 21,847 assuming `Algebra D`. Formalizing that decomposition is the remaining step for the unrestricted result.

### 3. Every possible 32-bit input

A million random tests would have less than a 0.024% chance of finding a bug that affects one particular 32-bit input, assuming uniform sampling. Here, the test covers **every possible input** for three functions used in scientific computing and machine learning. It does that twice, once for each implementation.

Both C implementations use only integer arithmetic to evaluate sigmoid, tanh and the exponential directly on IEEE 754 binary32 encodings. The [fast path](binary32/entry.c) approximates the output bit pattern with a cubic polynomial. Inputs near a rounding boundary fall back to a [compact implementation](binary32/compact/entry.c) with **439 dyadic Chebyshev panels** and **589 single-ULP corrections**.

In exhaustive mode, the [host checker](binary32/check.py) covers all $2^{32}$ bit patterns, including both signed zeros, subnormals, infinities and NaNs. Each block contains $2^{20}$ consecutive outputs.

| Implementations | Functions | Inputs per function | Total outputs | SHA-256 blocks matched |
|--:|--:|--:|--:|--:|
| 2 | 3 | 4,294,967,296 | **25,769,803,776** | [**24,576 / 24,576**](checks/binary32.log) |

[Generator sources](binary32/generator/) · [Host sanitizer results](binary32/verification/linux-gnu-sanitizers.txt) · [RV32IM and Arm target measurements](binary32/README.txt)

### 4. Exact arithmetic on a laptop GPU

Each polynomial in the largest test has 65,536 coefficient slots, each wide enough for a number with more than 500 decimal digits. The GPU breaks the multiplication into smaller problems that it can solve in parallel, then reconstructs the exact answer. **Every coefficient matched** the independent CPU calculation.

The [Metal kernels](polynomial-products/rns.metal) multiply polynomials in $(\mathbb{Z}/q\mathbb{Z})[X]/(X^{65536}+1)$ with **1,747-bit coefficients**. A residue number system decomposes each product into 114 prime-field convolutions. The GPU fuses the middle number-theoretic transform stages with pointwise multiplication in threadgroup memory.

For a signed convolution coefficient $x$ and prime product $M$, the bound $\lvert x/M\rvert \lt 1/256$ leaves enough margin to [recover the Chinese remainder correction](polynomial-products/rns.metal#L62) with 16 fractional bits per term.

The [Apple M1 Pro run](polynomial-products/fused-full.log) matched the [GMP reference](polynomial-products/exact.cpp) on **8,388,608 coefficients** across 128 random products. The GPU command buffers took **23.0138 seconds** in total, excluding host setup, copying and verification. [Two adversarial cases](polynomial-products/READ-ME.txt) exercised carry propagation and negative wraparound.

### 5. Solving 25 million game positions

Pick any positive odd number up to 50,000,001. In Althöfer’s alternating Collatz game, the solver can tell you which player wins with perfect play. Some branches reach numbers above **one trillion**, yet the winning player can force the game to end in **148 moves or fewer**.

At an odd state $n\gt 1$, a player chooses the odd part of $3n-1$ or $3n+1$. Reaching 1 wins. [Retrograde analysis](collatz-game/retrograde.cpp) resolves a finite graph while leaving exits unknown. A [sparse extension](collatz-game/extend.cpp) then supplies the missing witnesses beyond that graph.

The [independent C++ checker](collatz-game/audit.cpp) recomputes both successors. From a winning state, one move to a lower-ranked losing state is enough. From a nonterminal losing state, both moves must lead to lower-ranked winning states. Strict descent certifies termination against every legal reply.

| Odd starts covered | Nonterminal witnesses checked | Largest witnessed state | Certified move bound |
|--:|--:|--:|--:|
| **25,000,001** | **86,424,490** | 1,072,045,451,341 | 148 |

The [certificate](collatz-game/audit50.json) covers every odd start through 50,000,001. The [all-starts problem](collatz-game/READ-ME.txt) remains open.

### 6. Computation with a single rewrite rule

How much of a computer can you build from one rule for rearranging symbols? In the pure S system, the rule copies one part of an expression and feeds it to two others. The hard part is reading a meaningful computation out of the growing expression. The experiment tracks which outputs appear and whether they arrive in the correct order.

The [proposed computation model](pure-s/Pure-S.pdf) uses the single contraction $S\ x\ y\ z \longrightarrow x\ z\ (y\ z)$, an input-independent reduction schedule and an external one-turn stack reader. The [23 Lean modules](pure-s/verification/) cover selected reductions, [chronological ordering](pure-s/verification/Lean/Order.lean#L145) and [path equivalence](pure-s/verification/Lean/Cut.lean#L163). The universality interpretation depends on the reader's permitted operations.

The [literal reduction trace](pure-s/verification/Examples/chronicle.log) reached **6,854,897 symbols** after 9,814 steps. A separate [counter-machine test](pure-s/verification/Examples/tests.log) compared concrete and abstract semantics on 85,073 history–target pairs across 140 cases.

### 7. Finding patterns in an infinite sequence

Start with the digit 1. Replace every 1 with 12, every 2 with 23, every 3 with 14 and every 4 with 32. Repeat forever. The sequence starts **1, 2, 2, 3, 2, 3, 1, 4**.

Write consecutive stretches of the sequence as rows of a square matrix, starting each row one position later than the last. If the determinant is odd, the rows remain independent even after reducing every entry to a single bit. The question is how far you have to look to find such a matrix.

For Shallit’s four-letter fixed point, the [proposed bounds](hankel/proof.txt) place an odd Hankel determinant in every order interval $[N,6N]$ at fixed shift, and in every block of $5n$ shifts at fixed order $n$. The induction uses a local obstruction to linear prediction over $\mathbb{F}_2$.

[Gaussian elimination](hankel/proof_check.py) and an [independent Berlekamp–Massey implementation](hankel/crosscheck.py) checked **98,343 windows** for recurrence widths 1 through 63. The general induction remains a written argument.

### 8. Fitting 245,440 squares

Forty unit squares need a box seven units wide if you arrange them in a regular grid. **Rotate the central 16 by 45°** and the whole arrangement fits inside a box just **6.82843 units wide**. The middle panel shows exactly how the corners fit together.

![Three layouts generated from the checked coordinates. The enclosing side lengths are 3.98917, 6.82843 and 9.77676 for 11, 40 and 84 squares.](square-packing/layouts.svg)

The [C++ search](square-packing/search/) combines tilted strips, mixed orientations and pinwheel constructions. Of the [456 final layouts](square-packing/submission.csv), 381 use a smaller enclosing square than the first search found. The [independent geometry checker](square-packing/check.py) bins centers into spatial cells, applies the separating-axis theorem to nearby pairs and reconstructs each bounding square to a tolerance of $10^{-10}$.

The [scorecard](square-packing/verification.json) includes the public comparison and the 544 default grid layouts.

## Reproduction

All **57 Lean 4.36.0 modules** compiled in fresh build directories with warnings treated as errors. The **147 printed axiom reports** reference only `propext`, `Quot.sound` and `Classical.choice`. Hypotheses in a theorem statement still apply.

| Development | Modules | Axiom reports | Transcript |
|:--|--:|--:|:--|
| Reed–Solomon counterexamples | 19 | 56 | [Replay](coding-theory/counterexamples/replay.log) |
| Rate-1/16 threshold | 15 | 41 | [Replay](coding-theory/rate-16/proof/replay.log) |
| Pure S | 23 | 50 | [Replay](pure-s/verification/Lean/check.log) |

Run the finite checks with Python 3.11 from the repository root. The binary32 checker also requires a C compiler and a little-endian host.

```sh
python3 -B verify.py
python3 -B verify.py --examples
python3 -B binary32/check.py
python3 -B binary32/check.py --full
```

For the formal replay, install Lean and Lake 4.36.0 and supply the path to a built [mathlib checkout](checks/README.md#lean).

```sh
python3 -B verify.py --lean /path/to/mathlib4
```

[Verification record](checks/README.md) · [Finite checks](checks/finite.log) · [Strategy regeneration](collatz-game/READ-ME.txt) · [Metal build instructions](polynomial-products/READ-ME.txt)

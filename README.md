# Coding theory, formal verification & exact computation

How can you check a mathematical claim when it covers billions of cases? The eight projects here explore three ways to do it.

- **Test every input.** The [floating-point checker](binary32/check.py) runs two implementations of three functions on all 4,294,967,296 possible 32-bit inputs. Even a rounding error that occurs on just one input can change the result of the check.
- **Check a winning strategy.** To settle 25 million starting positions in a [two-player game](collatz-game/READ-ME.txt), the solver assigns each position a rank. A separate program checks that the winning player can force the rank to decrease on every move, regardless of the opponent’s reply.
- **Prove how many cases exist.** The [coding theory results](#reed-solomon-codes) use algebra to count more than four quintillion ways a test can give a misleading answer. Lean, a proof assistant, checks the mathematical steps that establish the count.

[Reed–Solomon codes](#reed-solomon-codes) · [Numerical kernels](#numerical-kernels) · [Discrete mathematics](#discrete-mathematics) · [Reproduction](#reproduction)

## Reed-Solomon codes

Reed–Solomon codes protect a message by turning it into a polynomial and recording its values at many points. Those extra values let a decoder recover the message even if some entries are corrupted.

The first question here is **whether combining two damaged messages can hide errors in both**. To see how, imagine a tiny code where the values at positions 0, 1 and 2 must lie on a straight line.

| Values at each position | 0 | 1 | 2 | Fits a line? |
|:--|--:|--:|--:|:--|
| First received word | 0 | 0 | 1 | No |
| Second received word | 0 | 1 | 1 | No |
| Sum | 0 | 1 | 2 | **Yes** |

Extend each line from its first two points. At position 2, the first word is one too high and the second is one too low. Their errors cancel in the sum.

Now multiply the second word by a weight before adding it to the first. **How many different weights can make the combination pass when the original pair fails on those same positions?**

Each such weight is called a *bad slope*. In the full problem, the weights come from a finite field, and a polynomial only needs to fit enough positions to meet a specified threshold. A conjecture put a ceiling on the number of bad slopes. The first proof below shows how a single pair of words can exceed that ceiling by a factor of **14.58**.

### Three counterexamples at block length 2²¹

At dimension $k=2^{20}$ and length $n=2^{21}$, three of the four inequalities in the [November 2026 formulation of Conjecture 5.1](coding-theory/counterexamples/README.md) fail. The largest gap occurs over the sextic extension of KoalaBear. The construction yields at least **4,009,245,024,241,067,461 distinct bad slopes** even when the decoder demands agreement on 2,159 additional positions.

| Field and quantity | Required agreement | Achieved agreement | Conjectured cap | Certified lower bound | Factor |
|:--|--:|--:|--:|--:|--:|
| [KoalaBear · bad slopes](coding-theory/counterexamples/Koala.lean#L60) | 1,116,048 | 1,118,207 | 274,980,728,111,395,087 | **4,009,245,024,241,067,461** | **14.58×** |
| [Mersenne–31 · bad slopes](coding-theory/counterexamples/Mersenne.lean#L44) | 1,116,024 | 1,116,160 | 16,777,215 | **51,079,032** | **3.04×** |
| [Mersenne–31 · list size](coding-theory/counterexamples/Mersenne.lean#L104) | 1,116,023 | 1,116,159 | 16,777,215 | **27,185,618** | **1.62×** |

For received words $f,g$ on an evaluation domain $D$, a slope $z$ is [bad](coding-theory/counterexamples/ReedSolomonMCA.lean#L37) if $f+zg$ agrees with a polynomial of degree below $k$ on a set $S\subseteq D$ of at least the required size, while $f$ and $g$ cannot both be fit by such polynomials on **that same set**. The requirement that one pair work for every certified slope is central to mutual correlated agreement.

#### KoalaBear · counting four quintillion slopes

Set $p=2^{31}-2^{24}+1$ and work over $\mathbb{F}_{p^6}$. The [construction](coding-theory/counterexamples/Counterexamples-review.pdf) specializes the previously published quotient-pencil method described in the [prior-work notes](coding-theory/counterexamples/README.md). Its key step turns a count of polynomial root sets into a count of distinct field elements.

1. **Quotient the domain.** On the subgroup of $2^{21}$ roots of unity, $x\mapsto x^{4096}$ gives [512 fibers of size 4,096](coding-theory/counterexamples/FieldFibers.lean).
2. **Force coefficient agreement.** For each 272-element subset of the 511 nonidentity images, form its monic vanishing polynomial. Group them by the coefficients of degrees 258 through 271 and by the product of their roots. The largest group has size at least

$$
L=\left\lceil\frac{\binom{511}{272}}{512\cdot p^{14}}\right\rceil
=4{,}009{,}245{,}024{,}241{,}067{,}461.
$$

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

#### Mersenne–31 · two contradictions from one list

Over the quartic extension of $`\mathbb{F}_{2^{31}-1}`$, take a coset of the subgroup of order $2^{21}$ inside the norm-one group. Project it by $\chi(v)=(v+v^{-1})/2$. The [Chebyshev identity](coding-theory/counterexamples/FoldGeometry.lean) $`T_{2048}(\chi(v))=\chi(v^{2048})`$ partitions this domain into 1,024 fibers of size 2,048.

Quadratic-character restrictions at $+1$ and $-1$ sharpen the [count of polynomials in one list](coding-theory/counterexamples/FoldCount.lean). A single list in dimension $k+1$ then yields [two lower bounds](coding-theory/counterexamples/FoldConvert.lean). Evaluation outside the domain separates 51,079,032 slopes. Shortening at a frequently matched coordinate leaves at least 27,185,618 messages at every positive interleaving depth.

These two results concern a projected domain and a $2^{-100}$ target. The KoalaBear list-size inequality and the exact thresholds for the three counterexamples remain open in this work.

### A one-error transition at rate 1/16

For $n=32768$, $k=2048$ and $q=65537^9$, the 128-bit budget is **65,545 bad slopes**. For the triangle class, increasing the error radius from 21,847 to 21,848 takes the maximum from within budget to strictly above it.

| Error radius | Result | Scope |
|--:|:--|:--|
| 20,480 | [61,443 distinct slopes](coding-theory/rate-16/proof/Boundary.log), versus 40,962 from the shifted construction | Explicit field enumeration |
| 21,847 | [Last safe integer radius](coding-theory/rate-16/proof/Decision.lean#L19) | Lean theorem for the [triangle class](coding-theory/rate-16/proof/Triangle.lean), with three noncollinear polynomial pairs each matching jointly on at least 10,696 sites |
| 21,848 | [65,547 distinct slopes](coding-theory/rate-16/proof/Example.log), two over budget | [Unconditional failure](coding-theory/rate-16/proof/Endpoint.lean) |

The [paper](coding-theory/rate-16/Threshold.pdf) proposes a general upper bound using first derivatives and resultant multiplicities. [`Interval.from_algebra`](coding-theory/rate-16/proof/Bridge.lean#L42) derives the exact maximum of 65,544 at radius 21,847 assuming `Algebra D`. Formalizing that decomposition is the remaining step for the unrestricted result.

## Numerical kernels

### Integer-only binary32 · exhaustive verification

Two C implementations evaluate sigmoid, tanh and the exponential directly on IEEE 754 binary32 encodings. The [fast path](binary32/entry.c) approximates the output bit pattern with a cubic polynomial. Inputs near a rounding boundary fall back to a [compact implementation](binary32/compact/entry.c) with **439 dyadic Chebyshev panels** and **589 single-ULP corrections**.

In exhaustive mode, the [host checker](binary32/check.py) covers all $2^{32}$ bit patterns, including both signed zeros, subnormals, infinities and NaNs. Each block contains $2^{20}$ consecutive outputs.

| Implementations | Functions | Inputs per function | Total outputs | SHA-256 blocks matched |
|--:|--:|--:|--:|--:|
| 2 | 3 | 4,294,967,296 | **25,769,803,776** | [**24,576 / 24,576**](checks/binary32.log) |

[Generator sources](binary32/generator/) · [Host sanitizer results](binary32/verification/linux-gnu-sanitizers.txt) · [RV32IM and Arm target measurements](binary32/README.txt)

### Exact negacyclic convolution on Apple Silicon

The [Metal kernels](polynomial-products/rns.metal) multiply polynomials in $(\mathbb{Z}/q\mathbb{Z})[X]/(X^{65536}+1)$ with **1,747-bit coefficients**. A residue number system decomposes each product into 114 prime-field convolutions. The GPU fuses the middle number-theoretic transform stages with pointwise multiplication in threadgroup memory.

For a signed convolution coefficient $x$ and prime product $M$, the bound $\lvert x/M\rvert \lt 1/256$ leaves enough margin to [recover the Chinese remainder correction](polynomial-products/rns.metal#L62) with 16 fractional bits per term.

The [Apple M1 Pro run](polynomial-products/fused-full.log) matched the [GMP reference](polynomial-products/exact.cpp) on **8,388,608 coefficients** across 128 random products. The GPU command buffers took **23.0138 seconds** in total, excluding host setup, copying and verification. [Two adversarial cases](polynomial-products/READ-ME.txt) exercised carry propagation and negative wraparound.

## Discrete mathematics

### Well-founded strategy certificates for the alternating Collatz game

At an odd state $n\gt 1$, a player chooses the odd part of $3n-1$ or $3n+1$. Reaching 1 wins. [Retrograde analysis](collatz-game/retrograde.cpp) resolves a finite graph while leaving exits unknown. A [sparse extension](collatz-game/extend.cpp) then supplies the missing witnesses beyond that graph.

The [independent C++ checker](collatz-game/audit.cpp) recomputes both successors. A winning state needs one lower-ranked losing successor. A nonterminal losing state needs two lower-ranked winning successors. Strict descent certifies termination against every legal reply.

| Odd starts covered | Nonterminal witnesses checked | Largest witnessed state | Certified move bound |
|--:|--:|--:|--:|
| **25,000,001** | **86,424,490** | 1,072,045,451,341 | 148 |

The [certificate](collatz-game/audit50.json) covers every odd start through 50,000,001. The [all-starts problem](collatz-game/READ-ME.txt) remains open.

### Operational semantics of the pure S combinator

The [proposed computation model](pure-s/Pure-S.pdf) uses the single contraction $S\ x\ y\ z \longrightarrow x\ z\ (y\ z)$, an input-independent reduction schedule and an external one-turn stack reader. The [23 Lean modules](pure-s/verification/) cover selected reductions, [chronological ordering](pure-s/verification/Lean/Order.lean#L145) and [path equivalence](pure-s/verification/Lean/Cut.lean#L163). The universality interpretation depends on the reader's permitted operations.

The [literal reduction trace](pure-s/verification/Examples/chronicle.log) reached **6,854,897 symbols** after 9,814 steps. A separate [counter-machine test](pure-s/verification/Examples/tests.log) compared concrete and abstract semantics on 85,073 history–target pairs across 140 cases.

### Hankel determinants over the binary field

For Shallit’s four-letter fixed point, the [proposed bounds](hankel/proof.txt) place an odd Hankel determinant in every order interval $[N,6N]$ at fixed shift, and in every block of $5n$ shifts at fixed order $n$. The induction uses a local obstruction to linear prediction over $\mathbb{F}_2$.

[Gaussian elimination](hankel/proof_check.py) and an [independent Berlekamp–Massey implementation](hankel/crosscheck.py) checked **98,343 windows** for recurrence widths 1 through 63. The general induction remains a written argument.

### Geometric optimization of 245,440 unit squares

![Three layouts generated from the checked coordinates. The enclosing side lengths are 3.98917, 6.82843 and 9.77676 for 11, 40 and 84 squares.](square-packing/layouts.svg)

The [C++ search](square-packing/search/) combines tilted strips, mixed orientations and pinwheel constructions. The final [456 layouts](square-packing/submission.csv) improved 381 of the initial configurations. The [independent geometry checker](square-packing/check.py) bins centers into spatial cells, applies the separating-axis theorem to nearby pairs and reconstructs each bounding square to a tolerance of $10^{-10}$.

For 40 squares, rotating the central 16 by 45° reduces the enclosing side from 7 to **6.82843**. The [scorecard](square-packing/verification.json) includes the public comparison and the 544 default grid layouts.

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

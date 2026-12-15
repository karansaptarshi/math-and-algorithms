# Three counterexamples and a transfer lemma

Private mathematical review files • 12 December 2026

Start with [Counterexamples-review.pdf](Counterexamples-review.pdf). Its nine pages give the statements, mathematical proofs, prior work and Lean theorem names. The 19 Lean sources are included with all local imports. No external submission has been made.

## Compare the precise statements

[Chojecki, Conjecture 5.1](https://opencryptology.org/2026/1479), in the version listed on November 13, 2026, has four inequalities. All use length 2,097,152 and dimension 1,048,576. Each certified lower count below holds at a strictly larger agreement, so the same witnesses work at the conjectured agreement.

| Equation and quantity | Conjectured agreement | Cap | Witness agreement | Certified lower count |
| --- | ---: | ---: | ---: | ---: |
| (5.3) KoalaBear MCA | 1,116,048 | 274,980,728,111,395,087 | 1,118,207 | 4,009,245,024,241,067,461 |
| (5.3) Mersenne–31 MCA | 1,116,024 | 16,777,215 | 1,116,160 | 51,079,032 |
| (5.4) KoalaBear list | 1,116,047 | 274,980,728,111,395,087 | — | Unresolved here |
| (5.4) Mersenne–31 list | 1,116,023 | 16,777,215 | 1,116,159 | 27,185,618 |

The KoalaBear field is the sextic extension at the 128-bit target. The Mersenne–31 rows use the quartic extension at the separate 100-bit comparison target. The primes, extension cardinalities, evaluation sets and budgets are proved inside Lean. All three arguments are existence proofs. The arithmetic programs avoid enumerating an enormous number of witnesses.

1. In ReedSolomonMCA.lean read MCA.Bad (line 37) and MCA.Within. The witness uses one set for all conditions. In InterleavedLists.lean read MCA.Member (line 25), MCA.ListWithin (line 30) and MCA.list_inj (line 278). At dimension below the domain size, distinct messages yield distinct codewords. Use depth one for (5.4).
2. In Koala.lean compare MCA.Orbit.koala2 (line 60), koala_contradiction (line 122) and koala_explicit (line 144). The last is unconditional and uses GaloisField. The KoalaBear construction applies [the public OrbitPencil argument](https://github.com/proximity-prize/proximity-prize/blob/224323f053d0d1dfa78d7b9625194fe0133f04bc/ProximityPrize/SubmissionUpper/OrbitPencil.lean) at the new length. The original construction also suffices via Lemma 3 in the revised paper. The larger count is a specialization of an existing method. Additional KoalaBear inequalities at lower rates are in koala4, koala8 and koala16.
3. In Mersenne.lean compare MCA.Fold.m31_counts, m31_contradiction and m31_explicit. The last proves existence of admissible shifts and handles every such shift. The projected twin coset is from [Chojecki, Definition 9.13](https://opencryptology.org/2026/1463). The two evaluation restrictions appear in FoldSign.lean. Both counts use the same list one dimension higher.
4. Read Pullback.lean for MCA.Pullback.iff_fit, MCA.Pullback.bad and MCA.Pullback.marked. The first proves the equivalence for any eligible support, the second gives the single-slope conclusion, and the third gives a simultaneous lift with a common omitted label. No import of the external protocol code is needed. The earlier KoalaBear support identification relies on reading the linked construction. The numerical counterexample in Koala.lean is proved separately.
5. The Mersenne–31 results concern a projected domain outside the [main smooth-domain condition](https://opencryptology.org/2026/680/versions/20261114T033714Z.pdf#page=9). See Sections 5–7. The two computed caps and the direct alternative derivation in Section 7 can be checked with compare.py. Original-audit.md records an independent AI-assisted reading of the earlier six-page draft. The numbered corrections and attribution have been incorporated in this revision.
6. HalfRate.lean and PowerMCA.lean include an independent upper-bound argument. Those files are also included with the four-fiber construction in the separate Four-fibers-Lean.zip package, which contains the companion Half-rate.pdf. Goldilocks.txt describes the additional list cases from GoldList.lean.

## Reproduce

Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, and [mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) were used. With that version of lake on the PATH, Python 3.9 or later, and a mathlib checkout with dependencies and its compiled cache, run from the extracted directory on macOS or Linux.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B replay.py /path/to/mathlib4
python3 -B check_koala.py
python3 -B check_mersenne.py
python3 -B check_gold.py
python3 -B compare.py
```

The replay copies the 19 local sources into a fresh temporary directory and compiles them in dependency order with warnings as errors. Check the axiom reports in replay.log. There are 56 reports. Only propext, Classical.choice and Quot.sound occur for the named final results. The independent scripts have no third-party Python dependencies. Their saved outputs are arithmetic.log, mersenne.log, gold.log and compare.log. The PDF sources use standard LaTeX packages and were built with Tectonic.

## Status

These arguments and their formal proofs were developed with material AI assistance. A human author still needs to verify the mathematical interpretation and prior work and take responsibility for any submitted paper. No novelty, prize eligibility, peer review or payment is claimed. These counterexamples concern specific bounds in a research preprint. They leave the full [Proximity Prize](https://proximityprize.org/) threshold problem unsolved. The [organizer's terms](https://proximityprize.org/terms/) describe the separate requirements for public posting, peer-reviewed acceptance, authorship and disclosure.

# A sharp interval for mutual correlated agreement at rate 1/16

Private AI-generated mathematics for review • 13 December 2026

Start with [Threshold.pdf](Threshold.pdf). It presents a proposed proof for all pairs of received words on a specified range of fields and error counts. The specific field of size 65537⁹ has length 32,768, dimension 2,048 and a proposed last safe integer radius of 21,847. The 128-bit budget is 65,545. The exact upper relies on a hand argument. The archive has no human verification, peer-reviewed acceptance, timestamped public release or award.

## Most useful checks

| Question | Evidence | Remaining uncertainty |
|---|---|---|
| What improves on the public shifted bound? | Section 2 and the [explicit enumeration](proof/Boundary.log) give 61,443 distinct slopes at 20,480 errors against 40,962 from the cited formula. | Priority beyond the [compared work](blocks/Literature.md) remains open. |
| Is 21,848 unsafe? | Endpoint.lean proves existence of 65,547 bad slopes without an extraction hypothesis. [Example.py](proof/Example.py) gives explicit field arithmetic. | The lower bound also follows from earlier public work. |
| Is 21,847 safe for every pair? | Sections 3–8 propose a proof. [Bridge.lean](proof/Bridge.lean) derives the unrestricted cutoff and sharp maximum from a named algebraic hypothesis. | The decomposition into the data in Tangents.lean is not yet checked in Lean. |
| What is exact without that hypothesis? | Triangle.lean and Decision.lean prove the threshold for a fixed class admitting three noncollinear polynomial pairs with at least 10,696 joint sites each. | This class is narrower than the class in the grand challenge. |

## Review order

1. Check the repeated-root argument in Sections 5 and 6, especially the specialization of the auxiliary polynomial with its second parameter still free. Check the two resultant orders through degree drops. [Matrix.md](alternatives/Matrix.md) and [Valuation.md](alternatives/Valuation.md) are alternative arguments for these steps in the single-profile proof [Extraction.md](alternatives/Extraction.md). [Elementary.md](alternatives/Elementary.md) assembles the matrix version.
2. The passage to the formal result uses the smaller support in Section 10. Inspect the class Tangents, the predicate Split, then the hypothesis Algebra. The theorem from_algebra concludes the maximum at 21,847 errors is 65,544 and proves the decision for all integer radii, conditional on Algebra. Tangents, Density and Bridge derive the 15,618 exception cap. Families, Charging and FiveCover show why even 18,000 exceptions are sufficient.
3. [Four-graph alternative](alternatives/four/Extraction.pdf) takes a second derivative, with 16,617 exceptions. It targets Extraction directly. The alternative proof is also a private draft.
4. [Cycle.md](blocks/Cycle.md) gives a broader construction for MDS codes. The three-label case suffices for the main paper. The numerical scripts check specific claims and do not decide the general mathematical argument.

## Reproduction

Run the following from the extracted paper directory using Python 3.9+ with assertions enabled. These checks require no external packages. The two slope enumerations are independent of the Lean proofs. The optional command “python3 -B proof/Example.py example.json” writes explicit words and slope records to a new file.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -B Constants.py | diff - Constants.log
python3 -B proof/Boundary.py | diff - proof/Boundary.log
python3 -B proof/Example.py | diff - proof/Example.log
python3 -B alternatives/check.py | diff - alternatives/check.log
python3 -B alternatives/four/Check.py | diff - alternatives/four/Check.log
python3 -B blocks/Verify.py | diff - blocks/Verify.log
python3 -B blocks/Compare.py | diff - blocks/Compare.log
~~~

For Lean use version 4.36.0 and Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842 with the dependencies built or cached. From that Mathlib checkout, substitute the absolute path to the extracted proof directory.

~~~sh
lake env bash /path/to/paper/proof/replay.sh
~~~

The script copies the Lean sources to a fresh temporary directory and builds all 15 modules with warnings treated as errors. The [recorded transcript](proof/replay.log) omits the local temporary path. The printed dependencies use only propext, Classical.choice and Quot.sound. A hypothesis in a theorem's statement remains a hypothesis even when this axiom check passes.

The two PDFs can be typeset from their respective TeX sources with Tectonic. The [Proximity Prize guidelines](https://proximityprize.org/) and [program terms](https://proximityprize.org/terms/) govern eligibility. This package is prepared for mathematical review only.

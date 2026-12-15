# Verification record

Local checks on 15 December 2026 used Apple Silicon, Python 3.11 and Lean 4.36.0. Run commands from the repository root. Logs from earlier experiments are kept next to their source files.

## Finite computations and simulations

```sh
python3 -B verify.py --examples
```

The [run transcript](finite.log) covers the five archived SHA-256 manifests, the two coding theory packages, the finite Hankel calculations, the square coordinates and four pure S simulations. The default run skips the longer simulations. The pure S example that reads literal reduction streams may take several minutes.

## Lean

Put Lean and Lake 4.36.0 on PATH. Use a built [mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) with dependencies and compiled cache present. Replace the example path with the checkout directory.

```sh
python3 -B verify.py --lean /path/to/mathlib4
```

The three underlying replay scripts were run separately in fresh build directories with warnings treated as errors. The 57 modules compiled and the output matched the preserved transcripts after removing the temporary directory line.

| Development | Modules | Printed axiom reports |
| --- | ---: | ---: |
| [Pure S](../pure-s/verification/Lean/check.log) | 23 | 50 |
| [Counterexamples](../coding-theory/counterexamples/replay.log) | 19 | 56 |
| [Rate 1/16](../coding-theory/rate-16/proof/replay.log) | 15 | 41 |

The reported dependencies were drawn from `propext`, `Quot.sound` and `Classical.choice`. In particular, the [general threshold theorem](../coding-theory/rate-16/proof/Bridge.lean) takes `Algebra D` as a hypothesis.

## Numerical kernels

```sh
python3 -B binary32/check.py --full
```

The [full run](binary32.log) built both C sources and compared 4,096 SHA-256 blocks of 1,048,576 outputs for each of the three functions per source. The short run samples eight blocks per function. These tests concern host compilation.

For polynomial multiplication, the [build instructions](../polynomial-products/READ-ME.txt) require macOS, Metal and GMP. The smaller [CPU run](polynomial-cpu.log) and [GPU run](polynomial-metal.log) used degree bound 32,768 and 868-bit coefficients. The larger 1,747-bit test is preserved in the [earlier transcript](../polynomial-products/fused-full.log).

## Alternating game

A fresh C++17 build of the [verifier](../collatz-game/audit.cpp) read the saved rank and extension tables and reproduced [the recorded output](../collatz-game/audit50.json) byte for byte. The [regeneration commands](../collatz-game/READ-ME.txt) rebuild both large tables locally. Allow about 1 GB of RAM and 300 MB of temporary disk space.

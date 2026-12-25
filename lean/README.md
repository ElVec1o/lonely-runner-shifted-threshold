# Lean 4 files

Seven modules formalise, in Lean 4 with Mathlib, the reduction-correctness part of the paper: the explicit good time, strict
locality with a margin, pinning, the anchor theorem (Theorem 6 of the paper, called S* in the files), and the headline
statement `cnf_shifted` for the explicit instance `shInst`/`shShift` built from a 3-CNF formula. The configuration and its case
analysis are Poliakova's (arXiv 2609.23952); the formalisation is ours. Nothing here concerns the unshifted Lonely Runner
Conjecture.

**Status: Lean check passed (GitHub Actions run 51660475137, 2026-12-24, standard axioms only).** Version 1.0.0 was released while it was pending; from version 1.0.1 on the result is part of the release.
Earlier, the build claim rested on single-module builds in the author's development tree. In those builds
all seven modules built, the key theorems depend only on the standard axioms `propext`, `Classical.choice`, `Quot.sound`, and the
sources contain no `sorry`, no `native_decide` and no added axiom (text search; `#print axioms` was run on 16 key theorems).
The headers of the seven files were edited after those builds (comments only; the code, after removing comments, is identical
to the built version), so the continuous-integration run is also the check that the files shipped here are intact. Written and
checked with AI assistance; not human-reviewed.

## Layout

```
lean/
  lakefile.toml  lean-toolchain  lake-manifest.json     (Lean v4.30.0, Mathlib v4.30.0, revision in the manifest)
  LRSpectrumFull.lean                                    (root module: imports ShiftCNFParams)
  LRSpectrumFull/
    LonelyNP.lean  LonelyNPSharp.lean  LonelyNPWindow.lean  LonelyNPRegime.lean  LonelyNPPin.lean   (copied from the archive, see VENDORED.md)
    ShiftedHardness/
      ShiftPol  ShiftPolPin  ShiftPolCover  ShiftAnchorS  ShiftCNFSys  ShiftCNF  ShiftCNFParams     (this repository)
```

Import order of the seven modules (all in namespace `ShiftedHardness`):

```
ShiftPol         imports  Mathlib, LonelyNP, LonelyNPRegime
ShiftPolPin      imports  ShiftPol
ShiftPolCover    imports  ShiftPol, ShiftPolPin
ShiftAnchorS     imports  ShiftPol
ShiftCNFSys      imports  LonelyNPPin, ShiftAnchorS
ShiftCNF         imports  ShiftPolCover, ShiftCNFSys
ShiftCNFParams   imports  ShiftCNF
```

## Versions

- Lean `leanprover/lean4:v4.30.0` (file `lean-toolchain`).
- Mathlib `v4.30.0`, git revision `c5ea00351c28e24afc9f0f84379aa41082b1188f` (file `lake-manifest.json`; the manifest is the one of the archive tag `v1.4.3`).

## Build

From the repository root, with `elan` installed:

    cd lean
    lake exe cache get          # prebuilt Mathlib; without it Mathlib is compiled from source (hours)
    lake build LRSpectrumFull.LonelyNP   # then, one module at a time, the modules in the order of scripts/ci/build.sh

`scripts/ci/build.sh` is the exact list and order used by the workflow `.github/workflows/ci.yml`. A single Lean process of
this project peaked at about 5.5 GB in earlier builds of the five copied modules, so build one target at a time and do not
run a parallel `lake build` of the whole tree on a small machine.

## What the statements cover (names, and the item of the paper)

| Lean (namespace `ShiftedHardness`) | Paper |
|---|---|
| `pol_wit` (t = 1/(2M) is lonely when 96b+3 <= M) | Lemma 10 |
| `pol_cover`, `pol_isML` (f <= 1/M everywhere, ML = 1/M) | Theorem 9(a), Corollary 11 |
| `pol_robust`, `pol_robust_8` (strict locality with margin) | Theorem 9(b) |
| `pol_pin` (pinning) | Corollary 11 |
| `shS_yes`, `shS_no`, `shS_exact`, `shS_isMLS`, `shS_card` (anchor + class system) | Theorem 6 |
| `cnf_sat_iff`, `cnf_shifted`, `cnf_shifted_card`, `cnf_shifted_exists`, `exists_params` | core of Theorem 1 |
| `poliakova_counterexample` (n >= 97, B = {1}) | not used in the paper's proof (data point) |

The headline `cnf_shifted`, in words: for every 3-CNF formula whose clauses have at least two literals over distinct odd
primes, and every M satisfying the stated size and divisibility conditions (`CnfHyp`), the explicitly defined shifted instance
has exactly M-1 distinct positive integer speeds with real starting positions; if the formula is satisfiable its maximal
loneliness is exactly 1/(|V|+1); if not, no time is (1/(|V|+1) - 1/(4(|V|+1)^2))-lonely.

## What is NOT formalised

- polynomial-time computability of the map (and the bit length of its output);
- NP membership of the shifted problem;
- NP-hardness of 3-SAT;
- thresholds c < 1 (Theorem 15), Theorem 18, Lemma 12 (the size bounds), the kill count (Lemma 13) and the numerical checks;
- the scale set B* of Theorem 15 (the Lean admissibility `Adm` requires scales coprime to 6);
- the Lean hypothesis `CnfHyp` is stronger than the paper's (C1), (C2) (it asks, besides the size conditions `pi_i + 1 <= M` and
  `q_C + 1 <= M` on the primes and clause moduli, `576 G + 3 <= M`, where G is the number of gadget classes; `cnf_shifted_exists`
  supplies M as a power of two), and the Lean instance uses the multiplier `rho mod Q`; the paper's multipliers are the j-th
  units, a different but equally admissible choice for clauses on three distinct variables;
- the shifts are real numbers in Lean; they are rational by inspection of the definitions, which is not a Lean theorem;
- `CNFData.rC` is `Classical.choose`; the instance depends on it only through `rC mod qC`.

The NP-completeness statement of the paper is a paper-level consequence of the formalised theorem and routine facts; it is not a
Lean theorem here.

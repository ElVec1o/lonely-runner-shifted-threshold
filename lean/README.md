# Lean 4 files

Thirty-five modules of this repository formalise, in Lean 4 with Mathlib, parts of the paper, and 62 modules are copied unchanged from
the archive repository (`VENDORED.md`). The configuration and its case analysis are Poliakova's (arXiv 2609.23952); the formalisation is ours.
Nothing here concerns the unshifted Lonely Runner Conjecture.

**Status.** Version 1.0.x: the five vendored modules and the seven modules of `ShiftedHardness/` (twelve in all) passed a clean build on
GitHub Actions (run 51660475137, 2026-12-24, standard axioms only for twelve key theorems). **Lean check of the added files: passed (GitHub Actions run 51855309056, 2026-12-25).** Version 1.1.0 adds `ShiftedHardness2/` (4 modules), `ShiftedNP/` (9) and `CookSAT/` (3) and the 46 archive modules they import. In
the author's development tree these were compiled module by module (single-module builds), `#print axioms` shows only `propext`,
`Classical.choice`, `Quot.sound` for the theorems listed below, and the sources contain no `sorry`, no `native_decide` and no added axiom
(text search and `scripts/ci/scan.py`). The headers of the copied new files were edited for this repository (comments only; after
removing comments the code is identical to the built version). The workflow runs the clean build of all of them. Written and checked with
AI assistance; not human-reviewed.

**Version 1.2.0 (new files).** Added: `ShiftedNP/PolyRed5` to `PolyRed15` and `ShiftedNP/Complete` (12 files of ours) and 11 archive modules (`CxGap*`, `LonelyNPGap*`, `LonelyNPWide`); 23 files in all. Lean check of the files added in 1.2.0: **clean CI build passed (GitHub Actions run 51865509333, 2026-12-25)** (the workflow job `npc`, 93 modules). In the development tree they were compiled module by module, `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`. The headers of the new files were edited for this repository (comments only; after removing comments the code is identical to the compiled version). The 1.1.0 files are byte for byte those of the passed run 51855309056; the header of `ShiftedNP/PolyRed4` (1.1.0) says that the map from 3-SAT is not shown to be polynomial; it is superseded by `PolyRed5` to `PolyRed15`.

## Layout

```
lean/
  lakefile.toml  lean-toolchain  lake-manifest.json     (Lean v4.30.0, Mathlib v4.30.0, revision in the manifest)
  LRSpectrumFull.lean                                    (root module)
  LRSpectrumFull/
    LonelyNP*.lean  Cx*.lean  CL*.lean  Karp*.lean  TM2*.lean  NPComplete.lean   (62 files copied from the archive, see VENDORED.md)
    ShiftedHardness/    ShiftPol ShiftPolPin ShiftPolCover ShiftAnchorS ShiftCNFSys ShiftCNF ShiftCNFParams          (7, version 1.0.x)
    ShiftedHardness2/   ShiftLift ShiftA0 ShiftSPM ShiftTwoSided                                                    (4, two-sided gap)
    ShiftedNP/          Endpoint Verify Member Bridge Final PolyRed1 PolyRed2 PolyRed3 PolyRed4                     (9)
                        PolyRed5 ... PolyRed15 Complete                                                              (12, version 1.2.0)
    CookSAT/            ExactSat ExactSatPT Hard                                                                   (3)
```

The four build sets of the workflow (`scripts/ci/modules_*.txt`, in dependency order, one `lake build` target each): `core` (12 modules),
`twosided` (the 12 and the 4 modules of `ShiftedHardness2/`, 16), `np` (the 12, the 9 and 3 modules above and the archive modules they need, 70), `npc` (the 70 and the 23 new modules, 93).

Import order inside the repository:

```
ShiftPol         imports  Mathlib, LonelyNP, LonelyNPRegime              ShiftPolPin    imports  ShiftPol
ShiftPolCover    imports  ShiftPol, ShiftPolPin                          ShiftAnchorS   imports  ShiftPol
ShiftCNFSys      imports  LonelyNPPin, ShiftAnchorS                      ShiftCNF       imports  ShiftPolCover, ShiftCNFSys
ShiftCNFParams   imports  ShiftCNF
ShiftLift        imports  LonelyNP, ShiftPol                             ShiftA0        imports  ShiftPolCover, ShiftLift
ShiftSPM         imports  ShiftAnchorS, ShiftLift                        ShiftTwoSided  imports  ShiftCNFParams, ShiftA0, ShiftSPM
Endpoint -> Verify (imports CxNP) -> Member (imports NPComplete), Bridge (imports ShiftCNFParams) -> Final
PolyRed1 (imports KarpCSP) -> PolyRed2;  PolyRed3 (imports PolyRed1, Final);  PolyRed4 (imports PolyRed2, PolyRed3)
ExactSat (imports KarpCSP) -> ExactSatPT -> Hard (imports NPComplete)
PolyRed5 (imports CxGap5d, PolyRed4) -> PolyRed6 (imports Bridge) -> PolyRed7 -> ... -> PolyRed15;  Complete (imports PolyRed15, Member, Hard)
```

## Versions

- Lean `leanprover/lean4:v4.30.0` (file `lean-toolchain`).
- Mathlib `v4.30.0`, git revision `c5ea00351c28e24afc9f0f84379aa41082b1188f` (file `lake-manifest.json`; the manifest is the one of the archive tag `v1.4.3`).

## Build

From the repository root, with `elan` installed:

    cd lean
    lake exe cache get          # prebuilt Mathlib; without it Mathlib is compiled from source (hours)
    cd .. && scripts/ci/build.sh core        # or twosided, np, npc: one `lake build` target at a time, in dependency order

`scripts/ci/build.sh SET` and `scripts/ci/modules_SET.txt` are the exact lists and order used by the workflow `.github/workflows/ci.yml`. A
single Lean process of this project peaked at about 6 GB in the builds in the development tree, so build one target at a time and do not run
a parallel `lake build` of the whole tree on a small machine.

## What the statements cover (names)

Namespace `ShiftedHardness` (Route R, 1.0.x; paper numbers refer to version 1.1.0):

| Lean | Paper |
|---|---|
| `pol_wit` (t = 1/(2M) is lonely when 96b+3 <= M) | Lemma 11 |
| `pol_cover`, `pol_isML` (f <= 1/M everywhere, ML = 1/M) | Theorem 10(a), Corollary 12 |
| `pol_robust`, `pol_robust_8` (strict locality with margin) | Theorem 10(b) |
| `pol_pin` (pinning) | Corollary 12 |
| `shS_yes`, `shS_no`, `shS_exact`, `shS_isMLS`, `shS_card` (anchor + class system) | Theorem 7 |
| `cnf_sat_iff`, `cnf_shifted`, `cnf_shifted_card`, `cnf_shifted_exists`, `exists_params` | core of Theorem 1 |
| `poliakova_counterexample` (n >= 97, B = {1}) | data point |

Namespace `ShiftedHardness` (two-sided gap, `ShiftedHardness2/`):

| Lean | Paper |
|---|---|
| `dist1_lip`, `lonelyS_lip`, `lift_dist`, `lift_wit`, `lift_lip` (`liftSh`: the lifting) | Lemma 14 |
| `polA0` (active set at the lonely time), `polShE`, `polShE_wit`, `polShE_lip` (the explicit three-runner rule) | Lemma 16 |
| `s2_yes`, `s2_no`, `s2_exact`, `s2_isMLS`, `shAnchor2_of_lift` | Theorem 15 |
| `cnf_shifted_two_sided`, `cnf_shifted_two_sided_card`, `cnf_shifted_two_sided_exists`, `cnf_shifted_strict`, `cnf_shifted_nonstrict`, `polE_isML` | core of Theorem 2 |

`cnf_shifted_two_sided`, in words: for every 3-CNF formula whose clauses have at least two literals over distinct odd primes and every M
satisfying `CnfHyp`, the explicitly defined instance `shShift2 D M` (Poliakova's anchor with three phases moved by eps = 1/(8M^2): speed 2 by
+eps, speed 2M-2 by -eps, speed M-3 by -eps when it is a rephased speed) has exactly M-1 distinct positive integer speeds (those of `shInst D M`);
if the formula is satisfiable its maximal loneliness is exactly 1/M + 1/(8M^2); if not, no time is (1/M - 1/(8M^2))-lonely; here
M = |V|+1. `cnf_shifted_strict`: a delta > 1/M with a delta-lonely time exists iff the formula is satisfiable; `cnf_shifted_nonstrict`: the
same for delta = 1/M and the non-strict form. The headline uses the explicit rule `polShE` (verified directly by `polShE_wit`, `polShE_lip`);
the generic lifting `liftSh` is proved and feeds `shAnchor2_of_lift`, but the equality of the explicit rule with `liftSh` at the active set is
not a Lean theorem.

Namespace `ShiftedNP` and `LonelyCx` (membership and hardness chains):

| Lean | Statement |
|---|---|
| `s_endpoint`, `checkS_sound`, `checkS_complete` | endpoint lemma for rational shifts; the Boolean verifier of the shifted problem `SHLONELY` is sound and complete, witness one natural number |
| `shlonely_npTm`, `shlonely1_npTm : NPtm SHLONELY1` | membership in NP in the sense of the archive's class `NPtm` (a verifier computed in polynomial time by a Mathlib `TM2` machine, finite alphabets, instances serialised over four letters), for every rational threshold and for the threshold 1/(n+1) |
| `shList_iff`, `shifted_np_summary` | set-level correctness: for `D` with `CnfHyp D M`, `Sat D.Phi <-> shList D M in SHLONELY1` and `(shList D M).length + 1 = M`; `shlonely_extends_lonely`: the shifted problem extends LONELY |
| `sat3_iff_sat3N`, `ptime_normAll`, `sat3_polyRed_sat3N : PolyRed SAT3 SAT3N` | a polynomial-time many-one reduction from 3-SAT to normalised 3-SAT |
| `normAll_shape`, `shapeOK_to_cnf`, `sat3_to_shlonely1_setlevel` | every normalised formula is a Route R instance; for every 3-SAT formula there are nu, `D : CNFData nu` and M with `phi in SAT3 <-> shList D M in SHLONELY1` (an existence statement, not a reduction map) |
| `exact1_iff_sat3`, `ptime_exactToSat`, `exact1_polyRed_sat3`, `tcsp_polyRed_sat3`, `sat3_npTm_hard : NPtmHard SAT3` | 3-SAT is NPtm-hard: every language in `NPtm` over a `SerPT` type reduces to 3-SAT by a `PTime` many-one reduction |

Version 1.2.0 (namespace `ShiftedNP`; clean CI build passed (GitHub Actions run 51865509333, 2026-12-25)):

| Lean | Statement |
|---|---|
| `polyRed_sat3N_shlonely1 : PolyRed SAT3N SHLONELY1`, `polyRed_sat3_shlonely1 : PolyRed SAT3 SHLONELY1` | a polynomial-time many-one reduction (the archive's `PolyRed`, `PTime` = the function algebra `PT`) from (normalised) 3-SAT to the shifted problem at the threshold 1/(n+1) |
| `ptime_red`, `red_iff`, `ptime_redF`, `redF_correct`, `runsF_correct`, `okB_iff` | the reduction `red` is `PTime`; `red phi in SHLONELY1 <-> phi in SAT3N`; correctness of the computable runner list; the shape test |
| `shlonely1_npTm_hard : NPtmHard SHLONELY1`, `shlonely1_np_complete : NPtm SHLONELY1 /\ NPtmHard SHLONELY1`, `shlonely1_np_complete'`, `shlonely1_np_complete_tm` | composition with `sat3_npTm_hard`; the third has the shape of the archive's `lonely_np_complete`; the last is the machine form (`TM2ComputableInPolyTime`, finite stack alphabets, via `polyRed_machine`) |

**Allowed statement.** The shifted Lonely Runner problem at the threshold 1/(n+1) (SHLONELY1) is NP-complete relative to NPtm, in Lean 4 (standard axioms only in the development tree; clean clean CI build passed for the new files (GitHub Actions run 51865509333, 2026-12-25)). This makes the NPtm statement formal for the non-strict problem at exactly 1/(n+1), and **not** for the strict or two-sided promise versions (not formalised end to end, not attempted). Limits: NP means NPtm (Mathlib multi-stack Turing machines with finite alphabets); the source type needs the `SerPT` hypothesis; the reductions are non-uniform in the machine; `PTime` is the archive's function-algebra stand-in (machine form via `polyRed_machine`; the machine-level soundness of `PT` is the archive's separate statement); tree serialisation over four letters; no single-tape simulation. The instance sizes of this reduction are polynomial of high degree (about C^6 log^3 C runners; M is a power of two in the convention of `CnfHyp`), not the small instances of Section 12 of the paper, which are a separate paper-level construction with n_0 = 64 s^4. The configuration and its case analysis are Poliakova's; the formalisation is ours.

Limits of the complexity statements (inherited from the archive's `NPComplete.lean`): NP means `NPtm`, Mathlib multi-stack machines with finite alphabets
and a four-letter tree serialisation; the reductions are non-uniform in the machine; `SAT3` is the archive's 3-SAT (clauses of at most three literals), not
the normalised `SAT3N`; membership of 3-SAT in `NPtm` is not claimed.

## What is NOT formalised

- polynomial-time computability of the map `D, M |-> shList D M` of version 1.1.0 (it uses `Classical.choose` for the CRT residues); version 1.2.0 instead gives a different, computable reduction (`PolyRed5` to `PolyRed15`) and the composition `shlonely1_np_complete` for the non-strict problem; the strict and two-sided promise versions, the map of Theorem 1 of the paper and Sections 12 and 13 of the paper are not formalised;
- the grid phases, the thresholds c/(n+1), the few-phase count, the constants c_0 > 1/8 (Remark 17 of the paper);
- thresholds c < 1 (Theorem 20), the extended rules of Remark 23, Theorem 24, Lemma 13 (the size bounds), the kill count (Lemma 18) and the numerical checks;
- the scale set B* of Theorem 20 (the Lean admissibility `Adm` requires scales coprime to 6);
- the Lean hypothesis `CnfHyp` is stronger than the paper's (C1), (C2) (besides `pi_i + 1 <= M` and `q_C + 1 <= M` it asks `576 G + 3 <= M`, G the number
  of gadget classes; `cnf_shifted_exists` supplies M as a power of two), and the Lean instance uses the multiplier `rho mod Q`; the paper's multipliers are
  the j-th units, a different but equally admissible choice for clauses on three distinct variables;
- the shifts are real numbers in `ShiftedHardness`; they are rational by inspection of the definitions, which is a Lean theorem only for `shShift`
  (`isRat_shShift`), not for `shShift2`;
- `CNFData.rC` is `Classical.choose`; the instance depends on it only through `rC mod qC`.

## Version 1.3.0 additions

42 modules: `GapHardness/` (15), `ShiftedGap/` (26), `UnaryLonelyInP` (1). They are byte-identical to the files built in the clean rebuild of the 134-module import closure on GitHub Actions (repository `ElVec1o/lrc-g1-s1-lean-ci`, run 51992010976, 2026-12-26; no sorry/native_decide/axiom, standard axioms only, 31 of 31 headline audits). The 97 older modules are unchanged (comment-stripped code identical to the CI versions). The root `LRSpectrumFull.lean` and `.github/workflows/ci.yml` of this repository do not include the new modules; use the external CI repository's `scripts/ci/closure.txt` for the build order. Statement fidelity: the semantic theorems (`G1_exists`, `G1_kappa`, `G1_plain`, `s1_semantic*`, `s1_gap_corollary`) are existence statements with no hardness content; hardness content is in `G1_PT`, `gap_np_hard`, `gap_np_hard_tm`, `gap_np_hard_pos` (unshifted gap problem at a/(n+1), a >= 53 at C = 2, promise NP-hardness, weak, non-uniform in the machine). Some file headers still say NOT COMPILED; they are historical.

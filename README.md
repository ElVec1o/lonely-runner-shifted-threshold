# NP-hardness of the shifted lonely runner problem at the threshold 1/(n+1) of the conjecture

Author: Vico Bonfioli (GitHub: ElVec1o). Version 1.1.0 (2026-12-25, UTC). Not peer reviewed; no human expert has read this paper.
Licence: code Apache-2.0, paper and text CC-BY-4.0 (see `LICENSE.md`).

**Lean check.** For the files of versions 1.0.x (the five vendored archive modules and the seven modules of Route R, twelve in all) a clean build on GitHub Actions passed (run 51660475137, https://github.com/ElVec1o/lonely-runner-shifted-threshold/actions/runs/51660475137, 2026-12-24, about 8 minutes): one target at a time, no error, and `#print axioms` of the twelve key theorems shows only `propext`, `Classical.choice`, `Quot.sound`. Lean check of the added files: **passed**: run 51855309056 (https://github.com/ElVec1o/lonely-runner-shifted-threshold/actions/runs/51855309056, 2026-12-25) built the 16-module set `twosided` and the 70-module set `np` one target at a time with no error, in about 8 and 16 minutes, and the audited theorems (19 and 20) print only `propext`, `Classical.choice`, `Quot.sound` (or fewer). Version 1.1.0 adds 62 modules (16 new ones of the two-sided gap, of membership in NP and of the NP-hardness of 3-SAT, and 46 further vendored archive modules that they import); they were compiled module by module in the author's development tree with standard axioms only, and the workflow `.github/workflows/ci.yml` (three jobs, started by hand) is the clean build that passed in the run above. What is and is not formalised: `lean/README.md`.

## What this is

A paper of 16 pages (page margin 1.0 in), `paper/paper.pdf` (source `paper/paper.tex`), with the Rust programs and outputs of its exact tests in `code/` and
74 Lean 4 modules in `lean/` (23 ours and 51 vendored from the archive). It concerns the shifted Lonely Runner Conjecture, which is false in general; it says nothing about
the unshifted conjecture, and nothing here bears on its truth.

## Abstract

For positive integers v_1,...,v_n and rational starting positions s_1,...,s_n put ML(V;s) = max_t min_i ||v_i t + s_i||, where ||.|| is
the distance to the nearest integer. The shifted Lonely Runner Conjecture asserts ML(V;s) >= 1/(n+1); it is false in general. We show
that, with v_i and s_i given in binary, deciding whether ML(V;s) >= 1/(n+1) is NP-complete, and that it is already NP-hard to
distinguish the value exactly 1/(n+1) from values below 1/(n+1) - 1/(4(n+1)^2). Moving three starting positions of the anchor by
1/(8(n+1)^2) gives a two-sided gap, the value exactly 1/(n+1) + 1/(8(n+1)^2) against values below 1/(n+1) - 1/(8(n+1)^2), so that the strict
inequality ML(V;s) > 1/(n+1) is NP-complete as well. Hard instances exist for every n beyond a polynomial in
the size of the formula, while for each fixed n the problem is polynomial. The hardness is weak (the speeds are of size exp(O(n^(1/3))),
not polynomial in n, with polynomial bit length). The proof combines an anchor configuration of Poliakova, whose loneliness function we
show to attain its maximum on an explicit grid of points, with residue-class gadgets whose speeds carry a common factor D, so that no
selector speeds are needed. The same method gives hardness at the thresholds c/(n+1) for every rational c in (255/256, 1]. We also prove
that approximating the covering radius of lonely-runner zonotopes and approximating the l_infinity covering radius of lattices are
equivalent up to a factor 1+epsilon. Nothing is claimed about the unshifted conjecture. The reduction-correctness part of the main
theorem, its two-sided form, membership of the problem in NP and the NP-hardness of 3-SAT (for Mathlib's multi-stack machines) have been
formalised in Lean 4; polynomial-time computability of the reduction map has not (see the status line above); the proofs were produced with
AI assistance and have not been read by a human expert.

(Plain-text rendering of the abstract of `paper/paper.tex`.)

## What is proved (on paper) and what is not

Proved on paper (the proofs are AI-produced; the Lean files cover only the part listed below):

1. Membership: deciding ML(V;s) >= 1/(n+1) with V and s in binary is in NP.
2. Main theorem: for a reduced 3-CNF formula Phi and every n >= n_0(s(Phi)) (n_0 = max(2^40, 7200 s^4 ln^2(2s)), s = number of variables plus
   clauses) there is a polynomial-time computable instance of n speeds and rational shifts with ML = 1/(n+1) if Phi is satisfiable and
   ML < 1/(n+1) - 1/(4(n+1)^2) if not. Hence NP-completeness and NP-hardness of the stated promise problem. Unsatisfiable formulas give
   explicit counterexamples to the shifted conjecture.
3. Two-sided gap and strict form (Theorem 2, Section 6): for the same speeds, phases in the grid (1/(8(n+1)^2))Z, ML = 1/(n+1) + 1/(8(n+1)^2)
   exactly if Phi is satisfiable and ML < 1/(n+1) - 1/(8(n+1)^2) if not (a lifting lemma moves three phases of the anchor by 1/(8(n+1)^2)). Hence
   both ML >= 1/(n+1) and ML > 1/(n+1) are NP-complete. Remark 17: the constant 1/8 can be any c < 1/4, thresholds c/(n+1) carry over, at most n^eps
   nonzero phases for each fixed eps (prescribed phases), and a heuristic (not a theorem) about the second peak 1/(M+1) of the base.
4. Thresholds c/(n+1) for every rational c in (255/256, 1] by the same method (Theorem 20 and its window).
5. The covering radius of lonely-runner zonotopes and the l_infinity covering radius of lattices are equivalent to approximate up to
   a factor 1+epsilon.
6. Extended local rules (Remark 23, qualified): E_n >= (1/191 - o(1)) n from the extended 9-to-8 rule on the scale set B*, and E_n >= (9/1271 - o(1)) n from the extended 19-to-17 rule on the scales 3^(4i) 5^(2j) u; these use only the cover f <= 1/M. Hardness in the window c_n in (1271/1280, 1] only for prime-valued M(n); the version for every fixed rational c is NOT proved (even-M resonances); the density 9/1280 is a lower bound for the family, not its optimum. Paper proof plus exact tests, not Lean.
7. Exact tests of the lemmas on specific instances (`code/` and Section 9 of the paper), including a kill count, the exactness of Poliakova's
   family and the lifted anchor of the two-sided gap, which are proved on paper and tested numerically.

**What this does NOT show.**

- Nothing about the unshifted Lonely Runner Conjecture (shifts are part of the input and essential to the gadgets).
- Nothing about how hard it is to prove the shifted conjecture or to decide it for a particular n; hard instances are produced only for
  n >= n_0 >= 2^40, and for each fixed n the problem is polynomial.
- Nothing about the minimum over shifts of ML(V;s) beyond Section 11 (covering radii).
- The hardness is weak: speeds of size exp(O(n^(1/3))) with polynomial bit length; with speeds in unary the problem is in P.
- Theorem 24 (shifted runners confined to one block) is a proof outline only; Remark 22 (wider windows, 19-to-17 rule) consists of
  sketches, and the kill count written for the 19-to-17 rule is false for even M = 270b, as stated in the paper.
- The hardness statements for lattices rest on the paper's own derivation from results of Haviv and Regev (through the earlier
  deposit cited below); the sources of Alcantara-Criado-Santos and of Cslovjecsek-Malikiosis-Naszodi-Schymura were not read for the paper.
- Not formalised in Lean: polynomial-time computability of the map from formulas to shifted instances (so the NP-hardness of the shifted
  problem is a paper statement and NP-completeness is NOT claimed in Lean), the grid phases, the thresholds c/(n+1), the few-phase count,
  the constants c_0 > 1/8, thresholds c < 1, Theorem 24, the size bounds, the kill count and the numerical checks (details in `lean/README.md`).
- The second-peak statement of Remark 17(iv) is a heuristic supported by exact data, not a theorem.
- Silver's Theorem 8.1 is cited, not audited by us (see below).

## Structure

- `paper/` : `paper.tex`, `paper.pdf` (16 pages). The bibliography is inside `paper.tex`.
- `code/` : Rust programs (standard library only, exact `i128` integer arithmetic), their outputs, and `code/README.md` with the commands and the table of what each program checks.
- `lean/` : the Lean 4 project: the modules of this repository in `lean/LRSpectrumFull/ShiftedHardness/` (seven, Route R), `ShiftedHardness2/` (four, two-sided gap), `ShiftedNP/` (nine, membership in NP and set-level correctness) and `CookSAT/` (three, NP-hardness of 3-SAT), and 51 modules copied unchanged from the archive repository (`lean/VENDORED.md`); `lean/README.md` has the statement table and what is not formalised.
- `.github/workflows/ci.yml` : the continuous-integration build of the Lean files in three jobs (`core`: the 12 modules of 1.0.x; `twosided`: 16 modules; `np`: 70 modules), started by hand, with the axiom audit of each; `scripts/ci/` : the scripts and module lists it calls.
- `LICENSE.md`, `CITATION.cff`, `.zenodo.json`, `CHANGES.txt`, `SHA256SUMS`.

## Relation to other deposits

- Technical report on the unshifted problem, whose dictionary between residue classes and runners and whose contact-point and clock lemmas
  the paper uses: "Deciding loneliness is NP-complete: papers, Lean 4 sources and exact checks", archive version 1.2.1 (version DOI
  10.5281/zenodo.25549988), concept DOI 10.5281/zenodo.25525017, https://github.com/ElVec1o/lonely-runner-np-complete. The five Lean modules
  copied into this repository are identical in the versions 1.2.1, 1.3.0 and 1.4.3 of that archive (copied from tag v1.4.3; `lean/VENDORED.md`).
- Covering-radius deposit used in Section 11: "Approximating the covering radius of lonely-runner zonotopes is Pi_2-complete in the weak sense",
  version 1.1.0, DOI 10.5281/zenodo.25604679 (concept DOI 10.5281/zenodo.25553523), https://github.com/ElVec1o/lonely-runner-zonotope-hardness.
- Related work on the same theorem: D. H. Silver, repository silverdavi/lonely-runner, tag v4.0.0 (24 December 2026, 11:08 UTC), Theorem 8.1, proves that deciding the shifted problem at the threshold 1/N is NP-complete, in the non-strict and the strict form and with a two-sided gap of order N^-2, by a different reduction (concept DOI 10.5281/zenodo.25305946; version DOI not checked). His tag is about nine hours before version 1.0.0 of this repository (2026-12-24, 20:23 UTC), so for NP-completeness of the shifted problem at exactly 1/N his theorem has the earlier date. Version 1.0.2 said that the strict form and the two-sided gap are not here; since version 1.1.0 they are (Theorem 2). What this repository has beyond his theorem, as we read it: a statement for every n >= n_0 with an explicit n_0 (in his statement N is chosen from the formula; whether his construction extends to every large N we have not checked), the thresholds c/(n+1) for c in (255/256, 1], an exact yes-value, and Lean checks. His version has Pi_2-type results on partly or fully free phases and a construction that does not depend on n >= 2^40, which this repository does not. We have not refereed his proof, and this paper does not use it.
- The anchor configuration, its case analysis and the bound E_n >= floor(n/287) are Poliakova's (arXiv 2609.23952); the paper credits
  her throughout, and credits Blanco, Criado and Santos (arXiv 2603.24784) for counterexamples to the shifted conjecture for 5 <= n <= 17.

## AI assistance

The statements, proofs, programs and text were produced by Anthropic's Claude models under the direction of the author, Vico Bonfioli,
who takes responsibility for the paper. No AI system is an author. The paper has not been peer reviewed and no human expert has read it.
The arguments were checked by hostile AI referee passes of the same model family as the authoring assistants (eleven in all: eight on earlier
and on final forms, one on Section 6, one on Remark 23 and one on version 1.1.0 as a whole, some with exact numerical tests); these are not independent of the authors' models and are not a substitute for human
review. The Lean files were written and checked with AI assistance and are not human-reviewed.

## How to rebuild

- Paper: `cd paper && pdflatex paper.tex` three times (no warnings, no overfull or underfull boxes, no undefined references; remove the auxiliary files afterwards).
- Code: each program on its own, for example `cd code/t2 && rustc -O --edition 2021 req1.rs -o req1 && ./req1`; commands for every
  output file are in `code/README.md`. Memory: observed peaks between 4 MB and about 0.6 GB.
- Lean: see `lean/README.md`. The workflow `.github/workflows/ci.yml` (started by hand from the Actions tab) is the reference build, in three
  independent jobs: SHA-256 check, source scan, `lake exe cache get`, then the modules of the set one `lake build` target at a time
  (`scripts/ci/build.sh core|twosided|np`, lists in `scripts/ci/modules_*.txt`), then `#print axioms` of the key theorems of the set
  (`scripts/ci/audit.sh`, names in `scripts/ci/axioms.py`): 12 theorems for `core`, 19 for `twosided`, 20 for `np`; the job fails on `sorryAx`, on
  any axiom other than `propext`, `Classical.choice`, `Quot.sound`, and on `sorry`, `native_decide` or an added axiom in the sources.
- Integrity: `shasum -a 256 -c SHA256SUMS` (or `sha256sum -c SHA256SUMS`) from the repository root.

## Limitations

Hard instances only for n >= 2^40; weak hardness; several parts are outlines or sketches (listed above and in the paper's Section 12);
the paper is not peer reviewed; the Lean check passed on GitHub Actions for the files of versions 1.0.x, and the check of the files added in 1.1.0 also passed (see the top of this file); the numerical programs are not formally verified and test specific sizes
only (none reaches n >= 2^40), so the proofs, not the tests, carry the claims.

## Citation

See `CITATION.cff` (GitHub's "Cite this repository"). Version 1.0.0: DOI 10.5281/zenodo.25613690. Concept DOI (all versions): 10.5281/zenodo.25613689. Version 1.0.1: DOI 10.5281/zenodo.25640080. Version 1.0.2: DOI 10.5281/zenodo.25640596. Version 1.1.0: DOI to be added after the release.

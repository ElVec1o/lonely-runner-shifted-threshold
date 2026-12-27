# NP-hardness of the shifted lonely runner problem at the threshold 1/(n+1) of the conjecture

Author: Vico Bonfioli (GitHub: ElVec1o). Version 1.3.0 (2026-12-28, UTC). Not peer reviewed; no human expert has read this paper.
Licence: code Apache-2.0, paper and text CC-BY-4.0 (see `LICENSE.md`).

**Lean check.** For the files of versions 1.0.x (the five vendored archive modules and the seven modules of Route R, twelve in all) a clean build on GitHub Actions passed (run 51660475137, https://github.com/ElVec1o/lonely-runner-shifted-threshold/actions/runs/51660475137, 2026-12-24, about 8 minutes): one target at a time, no error, and `#print axioms` of the twelve key theorems shows only `propext`, `Classical.choice`, `Quot.sound`. Lean check of the added files: **passed**: run 51855309056 (https://github.com/ElVec1o/lonely-runner-shifted-threshold/actions/runs/51855309056, 2026-12-25) built the 16-module set `twosided` and the 70-module set `np` one target at a time with no error, in about 8 and 16 minutes, and the audited theorems (19 and 20) print only `propext`, `Classical.choice`, `Quot.sound` (or fewer). Version 1.1.0 added 62 modules (16 new ones of the two-sided gap, of membership in NP and of the NP-hardness of 3-SAT, and 46 further vendored archive modules that they import); they were compiled module by module in the author's development tree with standard axioms only, and the workflow `.github/workflows/ci.yml` (four jobs, started by hand) is the clean build that passed in the run above. 

Version 1.2.0 adds 23 Lean files (12 of ours: `ShiftedNP/PolyRed5` to `PolyRed15` and `Complete`, and 11 vendored archive modules, `CxGap*`, `LonelyNPGap*`, `LonelyNPWide`); they were compiled module by module in the development tree with standard axioms only; **clean CI build passed (GitHub Actions run 51865509333, 2026-12-25)** (job `npc`, 93 modules, in the same workflow). The files of 1.1.0 are unchanged. What is and is not formalised: `lean/README.md`.

**Lean statement (1.2.0, clean CI build passed for the new files (GitHub Actions run 51865509333, 2026-12-25)).** The shifted Lonely Runner problem at the threshold 1/(n+1) (SHLONELY1) is NP-complete relative to NPtm, in Lean 4 (standard axioms only in the development tree; clean clean CI build passed for the new files (GitHub Actions run 51865509333, 2026-12-25)). This is formal for the non-strict problem at exactly 1/(n+1), and NOT for the strict or two-sided promise versions. Limits: NP means NPtm (Mathlib multi-stack Turing machines with finite alphabets); the source type needs the SerPT hypothesis; the reductions are non-uniform in the machine; polynomial time is the archive's function-algebra stand-in (machine form via polyRed_machine); tree serialisation over four letters; no single-tape simulation. The instance sizes of this Lean reduction are polynomial of high degree (about C^6 log^3 C runners), not the small instances of Section 12 of the paper. The configuration and its case analysis are Poliakova's; the formalisation is ours.

**Version 1.3.0 (2026-12-28), version DOI 10.5281/zenodo.25694142 (concept DOI of all versions 10.5281/zenodo.25613689).** Adds Section 14 (multiplicative gap: for the weak shifted problem it is NP-hard to distinguish ML >= 1/32 from ML < 43 ln n / n, so ML cannot be approximated within n/(1373 ln n) unless P = NP; promise-problem hardness only, tight up to the factor 1373 ln n; related work: Silver Theorem 8.1, Rossner-Seifert 1996, Eisenbrand-Rothvoss 2009, Lagarias 1985; we have read RS96 and the slides of a talk on ER09, not the full ER09 paper), a remark on weak hardness (Remark `rem:weak`: pseudo-polynomial, so no strong hardness unless P = NP), and a Lean paragraph. Lean: 42 modules added (`GapHardness/*` 15, `ShiftedGap/*` 26, `UnaryLonelyInP`), the files of the clean from-scratch rebuild of the 134-module closure on GitHub Actions (repository `ElVec1o/lrc-g1-s1-lean-ci`, run 51992010976, 2026-12-26: no sorry, native_decide or user axiom; standard axioms only; 31 of 31 headline audits). What they say: the S1/G1 'semantic' theorems are existence statements and carry no hardness content; the hardness content is in `G1_PT`, `gap_np_hard`, `gap_np_hard_tm`, `gap_np_hard_pos` (unshifted gap problem at the thresholds a/(n+1), a >= 53; promise NP-hardness, not NP-complete); there is no polynomial-time map for the shifted multiplicative gap in Lean. Not done in this repository: the root `lean/LRSpectrumFull.lean` and the workflow `ci.yml` do not import or build the 42 added modules; the CI record is the external run above.

## What this is

A paper of 31 pages (page margin 1.0 in), `paper/paper.pdf` (source `paper/paper.tex`), with the Rust programs and outputs of its exact tests in `code/` and
139 Lean 4 modules in `lean/` (97 of version 1.2.0, namely 35 ours and 62 vendored from the archive, and 42 added in 1.3.0). It concerns the shifted Lonely Runner Conjecture, which is false in general; it says nothing about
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
equivalent up to a factor 1+epsilon. Nothing is claimed about the unshifted conjecture. The threshold construction needs only two size conditions per instance (n = 2403 for three variables and one clause; exactly decided
pairs at n = 675, 1827, 4611); the uniform bound is n_0 = 64 s^4. With some starting positions prescribed and the others universally
quantified, the problem at exactly 1/(n+1) is Pi_2-complete (the all-phase problem is not proved). The problem at the threshold 1/(n+1) is
NP-complete relative to NPtm in Lean 4 (see the Lean statement above, with its limits; clean CI build passed for the new files (GitHub Actions run 51865509333, 2026-12-25)); the proofs were
produced with AI assistance and have not been read by a human expert.

(Plain-text rendering of the abstract of `paper/paper.tex`.)

## What is proved (on paper) and what is not

Proved on paper (the proofs are AI-produced; the Lean files cover only the part listed below):

1. Membership: deciding ML(V;s) >= 1/(n+1) with V and s in binary is in NP.
2. Main theorem: for a reduced 3-CNF formula Phi and every n >= n_0(s(Phi)) (n_0 = 64 s^4; versions 1.0.x and 1.1.0 had max(2^40, 7200 s^4 ln^2(2s)); s = number of variables plus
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
7. Instances (Section 12): only (C1) Q <= M and (C2) 96b+3 <= M are needed per instance; Lemma 13 (primorial count, n_0 = 64 s^4, program-checked for nu <= 100,000); a multiplier extension c < 2Q (Proposition 30); a parameter table (n = 2403 for one clause on three variables, 4323 for eight clauses, 12580 for nu = 5); the pairs at M = 676, 1828, 4612 (n = 675, 1827, 4611, class systems with nu <= 2, NOT reductions from reduced formulas) decided exactly by two routes (satisfiable: alive at 1/M, dead one unit above; unsatisfiable: dead at 1/M - 1/(4M^2), true value near 1/M - 2/(4M^2)). Only the rows with nu >= 3 of the table are instances of the reduction from reduced formulas.
8. Partly free starting positions (Section 13): Pi_2 membership (Theorem 32; coNP for unary speeds); the free-gadget dichotomy (Theorem 34; its box statement is the 1-Lipschitz property); partial-phase Pi_2-completeness at exactly 1/(n+1) for >= and > (Theorem 35, every n >= 64 (nu+mu+k)^4, one free runner per universal variable); local phase-extremality of the anchor (Proposition 37); a no-perfect-tiling lemma (38). SKETCH: thresholds. NOT proved: the all-phase problem (conditional Theorem 39, heuristic Proposition 40; an annealing search for a phase vector below 1/M found none and is no evidence). Silver's statements (2), (3), (4) are credited with the dated qualifier (see below); nothing here is a first.
9. Exact tests of the lemmas on specific instances (`code/` and Section 9 of the paper), including a kill count, the exactness of Poliakova's
   family and the lifted anchor of the two-sided gap, which are proved on paper and tested numerically.

**What this does NOT show.**

- Nothing about the unshifted Lonely Runner Conjecture (shifts are part of the input and essential to the gadgets).
- Nothing about how hard it is to prove the shifted conjecture or to decide it for a particular n; hard instances are produced only for
  n >= n_0(s) = 64 s^4 (uniform) or where the instance-level conditions of Section 12 hold (from n = 2403), and for each fixed n the problem is polynomial.
- Nothing about the minimum over shifts of ML(V;s) beyond Section 11 (covering radii).
- The hardness is weak: speeds of size exp(O(n^(1/3))) with polynomial bit length; with speeds in unary the problem is in P.
- The all-phase Pi_2 problem at exactly 1/(n+1) is not proved here (Section 13).
- The small instances of Section 12 with nu <= 2 are class systems, not instances of the NP-hardness reduction; the exactly decided pairs are not three-variable formulas.
- Theorem 24 (shifted runners confined to one block) is a proof outline only; Remark 22 (wider windows, 19-to-17 rule) consists of
  sketches, and the kill count written for the 19-to-17 rule is false for even M = 270b, as stated in the paper.
- The hardness statements for lattices rest on the paper's own derivation from results of Haviv and Regev (through the earlier
  deposit cited below); the sources of Alcantara-Criado-Santos and of Cslovjecsek-Malikiosis-Naszodi-Schymura were not read for the paper.
- Not formalised in Lean: the strict and two-sided promise versions, the map of Theorem 1 itself (the Lean reduction is a different, high-degree polynomial one), Sections 12 and 13, the grid phases, the thresholds c/(n+1), the few-phase count,
  the constants c_0 > 1/8, thresholds c < 1, Theorem 24, the size bounds, the kill count and the numerical checks (details in `lean/README.md`).
- The second-peak statement of Remark 17(iv) is a heuristic supported by exact data, not a theorem.
- Silver's Theorem 8.1 is cited, not audited by us (see below).

## Structure

- `paper/` : `paper.tex`, `paper.pdf` (16 pages). The bibliography is inside `paper.tex`.
- `code/` : Rust programs (standard library only, exact `i128` integer arithmetic), their outputs, and `code/README.md` with the commands and the table of what each program checks.
- `lean/` : the Lean 4 project: the modules of this repository in `lean/LRSpectrumFull/ShiftedHardness/` (seven, Route R), `ShiftedHardness2/` (four, two-sided gap), `ShiftedNP/` (twenty-one: membership in NP, set-level correctness, and in 1.2.0 the reduction `PolyRed5` to `PolyRed15` and `Complete`) and `CookSAT/` (three, NP-hardness of 3-SAT), and 62 modules copied unchanged from the archive repository (`lean/VENDORED.md`); `lean/README.md` has the statement table and what is not formalised.
- `.github/workflows/ci.yml` : the continuous-integration build of the Lean files in four jobs (`core`: the 12 modules of 1.0.x; `twosided`: 16 modules; `np`: 70 modules; `npc`: 93 modules, the 70 and the 23 new ones of 1.2.0), started by hand, with the axiom audit of each; `scripts/ci/` : the scripts and module lists it calls.
- `LICENSE.md`, `CITATION.cff`, `.zenodo.json`, `CHANGES.txt`, `SHA256SUMS`.

## Relation to other deposits

- Technical report on the unshifted problem, whose dictionary between residue classes and runners and whose contact-point and clock lemmas
  the paper uses: "Deciding loneliness is NP-complete: papers, Lean 4 sources and exact checks", archive version 1.2.1 (version DOI
  10.5281/zenodo.25549988), concept DOI 10.5281/zenodo.25525017, https://github.com/ElVec1o/lonely-runner-np-complete. The five Lean modules
  copied into this repository are identical in the versions 1.2.1, 1.3.0 and 1.4.3 of that archive (copied from tag v1.4.3; `lean/VENDORED.md`).
- Covering-radius deposit used in Section 11: "Approximating the covering radius of lonely-runner zonotopes is Pi_2-complete in the weak sense",
  version 1.1.0, DOI 10.5281/zenodo.25604679 (concept DOI 10.5281/zenodo.25553523), https://github.com/ElVec1o/lonely-runner-zonotope-hardness.
- Related work on the same theorem: D. H. Silver, repository silverdavi/lonely-runner, tag v4.0.0 (24 December 2026, 11:08 UTC), Theorem 8.1, proves that deciding the shifted problem at the threshold 1/N is NP-complete, in the non-strict and the strict form and with a two-sided gap of order N^-2, by a different reduction (concept DOI 10.5281/zenodo.25305946; version DOI not checked; statements (2), (3), (4) of his Theorem 8.1 concern all phases under truth-table reductions, partly prescribed phases under many-one reductions, and coNP for polynomial speeds; we read the parts on (2) and (3) only partially, re-derived the counting identities of his finite game and found no error in this partial read, and could not verify his padding step and few-phase variant; for the classification of our Theorem 35 his statement (3) has the earlier date). His tag is about nine hours before version 1.0.0 of this repository (2026-12-24, 20:23 UTC), so for NP-completeness of the shifted problem at exactly 1/N his theorem has the earlier date. Version 1.0.2 said that the strict form and the two-sided gap are not here; since version 1.1.0 they are (Theorem 2). What this repository has beyond his theorem, as we read it: a statement for every n >= n_0 with an explicit n_0 (in his statement N is chosen from the formula; whether his construction extends to every large N we have not checked), the thresholds c/(n+1) for c in (255/256, 1], an exact yes-value, and Lean checks. His version has Pi_2-type results on partly or fully free phases; since 1.2.0 our construction also has instance-level size conditions far below 2^40 (we make no comparison of merit). We have not refereed his proof, and this paper does not use it.
- The anchor configuration, its case analysis and the bound E_n >= floor(n/287) are Poliakova's (arXiv 2609.23952); the paper credits
  her throughout, and credits Blanco, Criado and Santos (arXiv 2603.24784) for counterexamples to the shifted conjecture for 5 <= n <= 17.

## AI assistance

The statements, proofs, programs and text were produced by Anthropic's Claude models under the direction of the author, Vico Bonfioli,
who takes responsibility for the paper. No AI system is an author. The paper has not been peer reviewed and no human expert has read it.
The arguments were checked by hostile AI referee passes of the same model family as the authoring assistants (thirteen in all: eight on earlier
and on final forms, one on Section 6, one on Remark 23, one on version 1.1.0 as a whole, and for the material added in 1.2.0 two referee-and-test passes, one on Section 12 and one on Section 13, each of the two sections derived by one authoring pass of a larger model of the same family; the assembled text of 1.2.0 was not read by a further pass; some with exact numerical tests); these are not independent of the authors' models and are not a substitute for human
review. The Lean files were written and checked with AI assistance and are not human-reviewed.

## How to rebuild

- Paper: `cd paper && pdflatex paper.tex` three times (no warnings, no overfull or underfull boxes, no undefined references; remove the auxiliary files afterwards).
- Code: each program on its own, for example `cd code/t2 && rustc -O --edition 2021 req1.rs -o req1 && ./req1`; commands for every
  output file are in `code/README.md`. Memory: observed peaks between 4 MB and about 0.6 GB.
- Lean: see `lean/README.md`. The workflow `.github/workflows/ci.yml` (started by hand from the Actions tab) is the reference build, in three
  independent jobs: SHA-256 check, source scan, `lake exe cache get`, then the modules of the set one `lake build` target at a time
  (`scripts/ci/build.sh core|twosided|np|npc`, lists in `scripts/ci/modules_*.txt`), then `#print axioms` of the key theorems of the set
  (`scripts/ci/audit.sh`, names in `scripts/ci/axioms.py`): 12 theorems for `core`, 19 for `twosided`, 20 for `np`, 32 for `npc`; the job fails on `sorryAx`, on
  any axiom other than `propext`, `Classical.choice`, `Quot.sound`, and on `sorry`, `native_decide` or an added axiom in the sources.
- Integrity: `shasum -a 256 -c SHA256SUMS` (or `sha256sum -c SHA256SUMS`) from the repository root.

## Limitations

Uniform hard instances only for n >= 64 s^4 (thresholds c < 1 keep n >= 2^40); instance-level conditions are weaker (Section 12); weak hardness; several parts are outlines or sketches (listed above and in the paper's Section 14);
the paper is not peer reviewed; the Lean check passed on GitHub Actions for the files of versions 1.0.x and 1.1.0; the check of the 23 files added in 1.2.0 also passed (GitHub Actions run 51865509333) (see the top of this file); the numerical programs are not formally verified and test specific sizes
only (the exactly decided pairs have n <= 4611 and are class systems with nu <= 2), so the proofs, not the tests, carry the claims.

## Citation

See `CITATION.cff` (GitHub's "Cite this repository"). Version 1.0.0: DOI 10.5281/zenodo.25613690. Concept DOI (all versions): 10.5281/zenodo.25613689. Version 1.0.1: DOI 10.5281/zenodo.25640080. Version 1.0.2: DOI 10.5281/zenodo.25640596. Version 1.1.0: DOI 10.5281/zenodo.25642359. Version 1.2.0: DOI 10.5281/zenodo.25643511. Version 1.2.0: DOI added after the release.

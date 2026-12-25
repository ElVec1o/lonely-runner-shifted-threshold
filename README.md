# NP-hardness of the shifted lonely runner problem at the threshold 1/(n+1) of the conjecture

Author: Vico Bonfioli (GitHub: ElVec1o). Version 1.0.2 (2026-12-26). Not peer reviewed; no human expert has read this paper.
Licence: code Apache-2.0, paper and text CC-BY-4.0 (see `LICENSE.md`).

**Lean check: passed.** A clean build of the Lean files on GitHub Actions (run 51660475137, https://github.com/ElVec1o/lonely-runner-shifted-threshold/actions/runs/51660475137, 2026-12-24, about 8 minutes) built the twelve modules (five copied archive modules and the seven modules of the paper), one target at a time, with no error, and printed `#print axioms` for the twelve key theorems: each depends only on `propext`, `Classical.choice` and `Quot.sound`. Version 1.0.0 was released while the check was pending; this version 1.0.1 states the passed check in the paper, README and metadata; the Lean, code and mathematical content are unchanged. What is and is not formalised is unchanged (see `lean/README.md`).

## What this is

A paper of 14 pages, `paper/paper.pdf` (source `paper/paper.tex`), with the Rust programs and outputs of its exact tests in `code/` and
seven Lean 4 modules in `lean/`. It concerns the shifted Lonely Runner Conjecture, which is false in general; it says nothing about
the unshifted conjecture, and nothing here bears on its truth.

## Abstract

For positive integers v_1,...,v_n and rational starting positions s_1,...,s_n put ML(V;s) = max_t min_i ||v_i t + s_i||, where ||.|| is
the distance to the nearest integer. The shifted Lonely Runner Conjecture asserts ML(V;s) >= 1/(n+1); it is false in general. We show
that, with v_i and s_i given in binary, deciding whether ML(V;s) >= 1/(n+1) is NP-complete, and that it is already NP-hard to
distinguish the value exactly 1/(n+1) from values below 1/(n+1) - 1/(4(n+1)^2); hard instances exist for every n beyond a polynomial in
the size of the formula, while for each fixed n the problem is polynomial. The hardness is weak (the speeds are of size exp(O(n^(1/3))),
not polynomial in n, with polynomial bit length). The proof combines an anchor configuration of Poliakova, whose loneliness function we
show to attain its maximum on an explicit grid of points, with residue-class gadgets whose speeds carry a common factor D, so that no
selector speeds are needed. The same method gives hardness at the thresholds c/(n+1) for every rational c in (255/256, 1]. We also prove
that approximating the covering radius of lonely-runner zonotopes and approximating the l_infinity covering radius of lattices are
equivalent up to a factor 1+epsilon. Nothing is claimed about the unshifted conjecture. The reduction-correctness part of the main
theorem has been formalised in Lean 4 (see the status line above); the proofs were produced with AI assistance and have not been read by
a human expert.

(Plain-text rendering of the abstract of `paper/paper.tex`.)

## What is proved (on paper) and what is not

Proved on paper (the proofs are AI-produced; the Lean files cover only the part listed below):

1. Membership: deciding ML(V;s) >= 1/(n+1) with V and s in binary is in NP.
2. Main theorem: for a reduced 3-CNF formula Phi and every n >= n_0(s(Phi)) (n_0 = max(2^40, 7200 s^4 ln^2(2s)), s = number of variables plus
   clauses) there is a polynomial-time computable instance of n speeds and rational shifts with ML = 1/(n+1) if Phi is satisfiable and
   ML < 1/(n+1) - 1/(4(n+1)^2) if not. Hence NP-completeness and NP-hardness of the stated promise problem. Unsatisfiable formulas give
   explicit counterexamples to the shifted conjecture.
3. Thresholds c/(n+1) for every rational c in (255/256, 1] by the same method (Theorem 15 and its window).
4. The covering radius of lonely-runner zonotopes and the l_infinity covering radius of lattices are equivalent to approximate up to
   a factor 1+epsilon.
5. Exact tests of the lemmas on specific instances (`code/`), including a kill count and the exactness of Poliakova's family, which are
   proved on paper and tested numerically.

**What this does NOT show.**

- Nothing about the unshifted Lonely Runner Conjecture (shifts are part of the input and essential to the gadgets).
- Nothing about how hard it is to prove the shifted conjecture or to decide it for a particular n; hard instances are produced only for
  n >= n_0 >= 2^40, and for each fixed n the problem is polynomial.
- Nothing about the minimum over shifts of ML(V;s) beyond Section 10 (covering radii).
- The hardness is weak: speeds of size exp(O(n^(1/3))) with polynomial bit length; with speeds in unary the problem is in P.
- Theorem 18 (shifted runners confined to one block) is a proof outline only; Remark 17 (wider windows, 19-to-17 rule) consists of
  sketches, and the kill count written for the 19-to-17 rule is false for even M = 270b, as stated in the paper.
- The hardness statements for lattices rest on the paper's own derivation from results of Haviv and Regev (through the earlier
  deposit cited below); the sources of Alcantara-Criado-Santos and of Cslovjecsek-Malikiosis-Naszodi-Schymura were not read for the paper.
- Not formalised in Lean: polynomial-time computability of the map, NP membership, NP-hardness of 3-SAT, thresholds c < 1, Theorem 18,
  the size bounds, the kill count and the numerical checks (details in `lean/README.md`).

## Structure

- `paper/` : `paper.tex`, `paper.pdf` (14 pages). The bibliography is inside `paper.tex`.
- `code/` : Rust programs (standard library only, exact `i128` integer arithmetic), their outputs, and `code/README.md` with the commands and the table of what each program checks.
- `lean/` : the Lean 4 project: the seven modules of the paper in `lean/LRSpectrumFull/ShiftedHardness/` and five modules copied unchanged from the archive repository (`lean/VENDORED.md`); `lean/README.md` has the statement table and what is not formalised.
- `.github/workflows/ci.yml` : the continuous-integration build of the Lean files (started by hand), with the axiom audit; `scripts/ci/` : the scripts it calls.
- `LICENSE.md`, `CITATION.cff`, `.zenodo.json`, `CHANGES.txt`, `SHA256SUMS`.

## Relation to other deposits

- Technical report on the unshifted problem, whose dictionary between residue classes and runners and whose contact-point and clock lemmas
  the paper uses: "Deciding loneliness is NP-complete: papers, Lean 4 sources and exact checks", archive version 1.2.1 (version DOI
  10.5281/zenodo.25549988), concept DOI 10.5281/zenodo.25525017, https://github.com/ElVec1o/lonely-runner-np-complete. The five Lean modules
  copied into this repository are identical in the versions 1.2.1, 1.3.0 and 1.4.3 of that archive (copied from tag v1.4.3; `lean/VENDORED.md`).
- Covering-radius deposit used in Section 10: "Approximating the covering radius of lonely-runner zonotopes is Pi_2-complete in the weak sense",
  version 1.1.0, DOI 10.5281/zenodo.25604679 (concept DOI 10.5281/zenodo.25553523), https://github.com/ElVec1o/lonely-runner-zonotope-hardness.
- Prior and parallel work on the same theorem: D. H. Silver, repository silverdavi/lonely-runner, tag v4.0.0 (24 December 2026, 11:08 UTC), Theorem 8.1, proves that deciding the shifted problem at the threshold 1/N is NP-complete, by a different reduction (concept DOI 10.5281/zenodo.25305946; version DOI not checked). His tag is about nine hours before our version 1.0.0 (2026-12-24, 20:23 UTC); NP-completeness of the shifted problem at exactly 1/(n+1) is his first. Added here: an explicit n_0 for every n >= n_0, thresholds c/(n+1) for c in (255/256, 1], and the Lean check of the reduction-correctness part. His version has a strict form, a two-sided gap and Pi_2-type results that are not here. We have not refereed his proof, and this paper does not use it.
- The anchor configuration, its case analysis and the bound E_n >= floor(n/287) are Poliakova's (arXiv 2609.23952); the paper credits
  her throughout, and credits Blanco, Criado and Santos (arXiv 2603.24784) for counterexamples to the shifted conjecture for 5 <= n <= 17.

## AI assistance

The statements, proofs, programs and text were produced by Anthropic's Claude models under the direction of the author, Vico Bonfioli,
who takes responsibility for the paper. No AI system is an author. The paper has not been peer reviewed and no human expert has read it.
The arguments were checked by hostile AI referee passes of the same model family as the authoring assistants (eight in all, on earlier
and on final forms, some with exact numerical tests); these are not independent of the authors' models and are not a substitute for human
review. The Lean files were written and checked with AI assistance and are not human-reviewed.

## How to rebuild

- Paper: `cd paper && latexmk -pdf paper.tex` (two passes are done by `latexmk`; the log has no warnings and no undefined references).
- Code: each program on its own, for example `cd code/t2 && rustc -O --edition 2021 req1.rs -o req1 && ./req1`; commands for every
  output file are in `code/README.md`. Memory: observed peaks between 4 MB and about 0.6 GB.
- Lean: see `lean/README.md`. The workflow `.github/workflows/ci.yml` (started by hand from the Actions tab) is the reference build:
  SHA-256 check, source scan, `lake exe cache get`, the twelve modules one `lake build` target at a time, then `#print axioms` of
  `pol_wit`, `pol_cover`, `pol_isML`, `pol_robust_8`, `poliakova_counterexample`, `shS_yes`, `shS_no`, `shS_exact`, `cnf_sat_iff`,
  `cnf_shifted`, `cnf_shifted_card`, `cnf_shifted_exists`; the job fails on `sorryAx`, on any axiom other than `propext`,
  `Classical.choice`, `Quot.sound`, and on `sorry`, `native_decide` or an added axiom in the sources.
- Integrity: `shasum -a 256 -c SHA256SUMS` (or `sha256sum -c SHA256SUMS`) from the repository root.

## Limitations

Hard instances only for n >= 2^40; weak hardness; several parts are outlines or sketches (listed above and in the paper's Section 11);
the paper is not peer reviewed; the Lean check passed on GitHub Actions for the files shipped here (see the top of this file); the numerical programs are not formally verified and test specific sizes
only (none reaches n >= 2^40), so the proofs, not the tests, carry the claims.

## Citation

See `CITATION.cff` (GitHub's "Cite this repository"). Version 1.0.0: DOI 10.5281/zenodo.25613690. Concept DOI (all versions): 10.5281/zenodo.25613689. Version 1.0.1: DOI 10.5281/zenodo.25640080. Version 1.0.2: see the GitHub release and the concept DOI (version DOI recorded after the release).

# Exact checks for "NP-hardness of the shifted lonely runner problem at the threshold 1/(n+1)" (version 1.2.0)

Plain Rust, standard library only, exact integer / `i128` arithmetic in every decision (floating point appears only in printed ratios).
Each folder is self-contained; programs that need `common.rs` declare it as a module. Build each program on its own, for example

    cd t2 && rustc -O --edition 2021 req1.rs -o req1 && ./req1

These programs check the lemmas and theorems on instances; they do not prove them. The files in `results/` are the outputs of the
programs as run (printed timings are those of the logged run). No absolute paths occur in any source or output.
Memory: every program was run with a ceiling between 300 MB and 1.5 GB; observed peaks were between 4 MB and about 0.6 GB.

| folder | program | what it checks | paper section |
|---|---|---|---|
| `t2/` | `req1.rs` (+ `common.rs`) | Poliakova's configuration `P_{M-1,B}`: the exact set `A = {t : f(t) >= 1/M}` by an exact sweep of the union of open forbidden arcs; compared with the grid `{a/(2M) : gcd(a,M)=1}` minus the kill formula; positive control (base only), negative controls (swapped rephase shifts, dropped added runner 9b); M up to 3001 | Sec. 9 |
| `t2/` | `req2.rs` (+ `common.rs`) | end-to-end test of the anchor theorem on the anchor M = 1009, B = {1,5,7}: all 2047 systems of at most three classes among the moduli 3, 5, 15 (gadget margin 1/(32 M^3)); controls C1 (no factor D), C2 (shifted gadget), C3 (multiplier 3c), C3b (multiplier 5c); independent exact evaluation of all 1008 runners for 25 systems | Sec. 9 |
| `t2/` | `req3.rs` | brute-force check of a coset form of the ternary-code covering statement; not used by any theorem of the paper | none |
| `refw/` | `req4.rs` | end-to-end slot test of the whole reduction on three genuine formula instances (nu = 3: one unsatisfiable formula with 8 clauses, two satisfiable ones): system of Lemma 6, multipliers, M, B, anchor, gadgets, n = M-1 speeds, `f_V` evaluated exactly at every slot | Sec. 9 |
| `refw/` | `n8.rs` | the eight-speed example with excess 1: the maximum over all $684$ candidate times of Prop. 3 is exactly 1/10 (twelve maximisers), and the $77$ closed forbidden arcs cover the circle (exact sweep) | Sec. 9 |
| `stage0r/` | `stage0r.rs` | Route R: `r01 M B` (the time 1/(2M) is lonely at 1/M; pinning of the set `{f >= 1/M - eta}`, eta = 1/(4M^2), to the grid; exact cover), `r1scan` (the condition 96b+3 <= M is exactly the witness condition), `r2eta M B eta_units` (margin version of strict locality), `e2e M B D|N` (end-to-end dichotomy on 55,295 systems; `N` = control without the factor D); mutants via the environment variable `MUT=1|2` | Sec. 4, 5, 9 |
| `g2/` | `g2.rs` | two-sided gap (Sec. 6, Sec. 9): `a M B full|none|part2` (active set at 1/(2M) and ML of the lifted anchor, exactly), `scan lo hi` (rule and ML for every M in a range, three scale sets each), `e2e M B D|N full|none exact|round woff` (end-to-end dichotomy on the 55,295 systems at the lifted level, controls, rounding of the gadget shifts, ladder of levels via the environment variable `WOFF`), `c1 M B [r]` (second-peak count and supremum outside the radius `r` units), `c2 M B` (pad variant, covering systems alive at 1/(M+1) - 1/(8M^2)) | Sec. 6, 9 |
| `n1/` | `req1.rs` (+ `common.rs`) | Lemma 18 (kill table) and its zero-clause on even and composite M: 227 exact checks, three independent routes per case, controls | Sec. 7, 9 |
| `n1/` | `req2.rs` (+ `common.rs`) | end-to-end anchor theorem on the even/composite anchors M = 1000, 1006, 999 (gadget margin 1/(32 M^3)); controls C1-C3 | Sec. 9 |
| `n1/` | `req3a.rs` (+ `common.rs`), `req3b.rs`, `range.rs` | `req3a [maxM [directMax]]`: kill table and survivors for every M in [97, maxM] (69,444,448 applications for maxM = 200000); `req3b`: the 19-to-17 rule of Poliakova's Table 1; `range 98 lo hi` and `range 1917 lo hi`: exhaustive grid test for every M in a range (9-to-8 rule resp. 19-to-17 rule) | Sec. 7, 9 |
| `n3/` | `req2n3.rs` (+ `common.rs`) | exact value check of the one-dilated-block reduction of Sec. 10 on the real anchor at M = 101 and M = 211 (budget ignored), controls | Sec. 10 |
| `n3/` | `req1n3.rs`, `pi2n3.rs` (+ `common.rs`) | two-scale lift and shift-line values on the Blanco-Criado-Santos five-speed example; exact second-peak value `pi_2` of the anchor | Sec. 10 |
| `bi/` | `req2.rs` | Section 12: parameter table (least `M` for three scale sets, bit lengths), Lemma 13(b),(c) (nu up to 100,000, all k with Theta_k <= 1e60; consecutive M and multiples of Theta_k), least uniform thresholds, the earlier uniform bound; `req2 a|b|c|d|e` runs one part, `req2 all` every part | Sec. 12, 9 |
| `bi/` | `req3.rs` | hypothesis checker H1..H10 of the instance theorem on 62 cases and four negative controls (exact `i128`; formulas by xorshift64, seed 20261226) | Sec. 12, 9 |
| `bi/` | `req1.rs` | exact decision of the three pairs of Table 2 (`req1 I1`, `req1 I2`, `req1 I2L`; second argument `A` (as in `req1 I2 A`) adds the direct sweep of all runners, Route A), two-sided versions, controls (`req1 CTL`); writes the instance files into `instances/` (speeds and shifts as integers over `U0 = 8 M^2 L`) | Sec. 12, 9 |
| `pi2/` | `r1.rs` | free-gadget dichotomy (Theorem 34) and Theorem 35 end to end: `r1 M one|two all|rand3|ctrlC1 [dropD]`; anchors M = 1009, 1024 (and 1000 as control), all systems of at most six classes among the moduli 3, 5, 15, one to three free rows | Sec. 13, 9 |
| `pi2/` | `r2.rs` | Proposition 37: `r2 t1 M B` (clean-point count), `r2 t2 M B trials` (random and adversarial perturbations in the box of radius 1/(4M^2)), `r2 t3 M B starts` (larger radii) | Sec. 13, 9 |
| `pi2/` | `r3.rs` | annealing probe for a phase vector below 1/M (`r3 k1 secs` is the control on five speeds, `r3 search M U|K2 secs 3 3`); heuristic, not evidence for PE | Sec. 13, 9 |

Commands behind the shipped outputs (all arguments as listed in the output headers):

* `stage0r r01 M 1` and `stage0r r01 M all` for M in 99, 100, 101, 128, 131, 201, 211, 1000, 1009, 1024, 2048, 3001 -> `stage0r/results/r01_all.out`;
  `stage0r r1scan` -> `t_scan.out`; `stage0r e2e M B D` for (1024; 1), (1024; 1,5,7), (1009; 1,5,7), (1009; 1) -> `e2e_all.out`
  (the last two lines with `N` instead of `D` are the controls without the factor D); `stage0r e2e M 1,5,7 D` for M = 1000, 1023, 1022, 2048
  -> `e2e_ctrl.out` (M = 1000 and 1023 share a prime with L = 15 and are expected to FAIL: the Chinese remainder slot needs gcd(M, L) = 1);
  `stage0r r2eta 1024 1,5,7 eta_units` and the same for M = 200, 1000 -> `r2eta.out`; `MUT=1` / `MUT=2` -> `t_mut1.out`, `t_mut2.out`.
* `n1/req1` -> `n1/results/req1.out`; `n1/req2` -> `req2_run1_E1E2.out` (instances E1, E2) and `req2b.out` (O9 and control C2);
  `n1/req3a 200000` -> `req3a.out`; `n1/req3b` -> `req3b.out`; `n1/range 98 97 2500` -> `range98.out`; `n1/range 1917 121 2500` -> `range1917.out`.
* `n3/req2n3`, `n3/req1n3`, `n3/pi2n3` -> `n3/results/req2.out`, `req1.out`, `pi2.out`.

Notes.
* Multipliers in `t2/req2.rs` and in `n1/req2.rs`: the multiplier of the j-th class with modulus Q is the j-th positive integer coprime to Q (so 1, 2, 4 for Q = 3).
  The covering system (0,3),(1,3),(2,3) therefore needs c = 4 > Q; it is a test system only and does not arise from the reduction (see Remark 8 in Sec. 3).
* `stage0r/stage0r.rs` uses the multipliers of the Route R hypotheses (c = rho mod Q for rho != 0, c = 1 for rho = 0) and enforces "equal (Q,c) implies equal rho".
* Negative controls are part of every folder: a test that cannot fail is not a test.
* The sweep in `common.rs` stores arcs as 32-bit numerators over 32-bit denominators; the sizes used (M <= 3001, speeds <= 6000, and the lifted instances of `refw/`) stay far from overflow, and cross-multiplications are done in `i128`.

Two-sided gap (`g2/`; build with `rustc -O --edition 2021 g2.rs -o g2`; outputs in `g2/results/`):
* `g2 a M B full` and `g2 a M B none` for M in 100, 101, 128, 131, 201, 211, 1009, 1024 and B in `1`, `all` -> `a_all.out`; `g2 a 99 1 part2`, `g2 a 99 1 full`, `g2 a 99 1 none`, `g2 a 99 all part2` -> `a3.out` (the case M = 99, where the speed 96 is also active; `part2` moves only the speeds 2 and 2M-2);
  `g2 scan 99 700` and `g2 scan 701 1100` -> `scan.out`.
* `g2 e2e M B D full exact 2` for (1009; 1), (1009; 1,5,7), (1024; 1), (1024; 1,5,7), (1022; 1), (1022; 1,5,7) and `... round 2` for (1009; 1,5,7), (1024; 1,5,7) -> `b1.out`;
  the controls (`none` at the lifted level, `full exact 3`, `N` instead of `D`, M = 1000, 1023, 2048) -> `b2.out`; the ladder (`WOFF=w g2 e2e 1009 1,5,7 D full exact 2`) -> `ladder.out`, `ladder2.out`.
* `g2 c1 M B [r]` for M in 101, 131, 201, 1009 -> `c1.out`, `c1b.out`; `g2 c2 1009 1,5,7` -> `c2.out`.
  The outputs are those of the logged runs; `a3.out` was reproduced byte for byte from this source.

Instances and partly free phases (`bi/`, `pi2/`; build with `rustc -O --edition 2021 FILE.rs -o NAME`):
* `bi/results/`: `req2_a.out` (parameter table), `req2_b.out`/`req2_b2.out` (Lemma 13(b): the first file is the interrupted slower run, the second the run reported), `req2_c.out`, `req2_d.out`, `req2_e.out`, `req3.out`, and the outputs of `req1` (`r1_I1.out`, `r1_I2.out`, `r1_I2L.out`, `r1_I2Lu.out`, `r1_CTL.out`; the instance name is the first line of each). `bi/instances/` has the instance files written by `req1` (`I1s`, `I1u`, `I2s`, `I2u`, `I2sL`, `I2uL`, and the `_` files, the two-sided versions).
* `pi2/results/`: one file per run, named `r1_M_anchor_mode.out`, `r2_t1_M.out`, `r2_t2_M.out`, `r2_t3_M.out`, `r3_*.out`; the header line of each gives the arguments. The outputs of the annealing probe depend on thread timing and are not byte reproducible; the others are (`req3`, `r2 t1 101` were re-run from these sources and matched apart from printed timings; `req1 I1` matched except for the Route A and bisection lines, which need the argument `A` resp. a longer run).
* Only comments and the directory name for the instance files were changed relative to the working files; the word REQUEST in one printed line was replaced by `the plan`.

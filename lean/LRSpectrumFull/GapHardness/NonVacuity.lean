/-
# Non-vacuity of the G1 statements at `C = 2`, `a = 53`.   STATUS: written, NOT compiled.

Seat LEAN_FIX1, 2026-12-27 (FIDELITY_G1S1 recommended action 2).
* `gapRedSem_53_2`      the hypothesis `a >= aLean C + 1` is met by `a = 53` at `C = 2`, so `G1_plain` applies and
                        `GapRedSem 53 2` holds.
* `exists_gapYes_53`    consequently a yes instance with `a = 53` exists (via `gapRedSem_iff_exists_yes`, which also
                        shows that this is ALL that `GapRedSem` says).
* `exists_gapNo_53_2`   and a no instance (`{1}`).
-/
import Mathlib
import LRSpectrumFull.GapHardness.G1
import LRSpectrumFull.GapHardness.SemTrivial
import LRSpectrumFull.GapHardness.ALean2

open LonelyNP LonelyNPGap LonelyNPRegime

namespace GapHardness

theorem gapRedSem_53_2 : GapRedSem 53 2 :=
  G1_plain 2 (by norm_num) 53 aLean_two_succ_le

theorem exists_gapYes_53 : ∃ V : Finset ℕ, GapYes V 53 :=
  (gapRedSem_iff_exists_yes 53 2 (by norm_num) (by norm_num)).1 gapRedSem_53_2

theorem exists_gapNo_53_2 : ∃ V : Finset ℕ, GapNo V 53 2 :=
  ⟨{1}, gapNo_singleton_one 2 53 (by norm_num) (by norm_num)⟩

end GapHardness

#print axioms GapHardness.gapRedSem_53_2
#print axioms GapHardness.exists_gapYes_53

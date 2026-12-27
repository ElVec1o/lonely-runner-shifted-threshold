/-
# `aLean 2 = 52`: the constant checked, so that `a = 53` is a legal value for `C = 2`.   STATUS: written, NOT compiled.

Seat LEAN_FIX1, 2026-12-27 (FIDELITY_G1S1 section 0 and recommended action 2).
`aLean C = 2C(clog_3 (Bp C) + 1) + 4C(2C+1)`, `Bp 2 = lcm(1,2,3) = 6`, `clog_3 6 = 2`, so `aLean 2 = 52`.
Only the inequality `aLean 2 <= 52` is proved (it is all that is needed for `53 >= aLean 2 + 1`).
-/
import Mathlib
import LRSpectrumFull.GapHardness.G1Plain

open LonelyNPGap

namespace GapHardness

lemma Bp_two : Bp 2 = 6 := by
  first
  | decide
  | rfl
  | (simp [Bp]; decide)

lemma aLean_two_le : aLean 2 ≤ 52 := by
  have hc : Nat.clog 3 (Bp 2) ≤ 2 := by
    rw [Bp_two]
    exact (Nat.clog_le_iff_le_pow (by norm_num)).2 (by norm_num)
  unfold aLean
  omega

/-- `a = 53` meets the hypothesis `a >= aLean C + 1` for `C = 2`. -/
lemma aLean_two_succ_le : aLean 2 + 1 ≤ 53 := by
  have := aLean_two_le
  omega

end GapHardness

#print axioms GapHardness.aLean_two_succ_le

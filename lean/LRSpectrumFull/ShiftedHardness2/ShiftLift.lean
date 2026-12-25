import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.ShiftedHardness.ShiftPol

/-!
# Lifting the witness (Lemma L) for shifted instances (two-sided delta of Route R)

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  A continuous-integration build of this file is pending (see the repository README).  Mathematical source: Lemma L of the paper (lifting the witness).

* `dist1_add_le`, `dist1_lip`: `|dist1 (y + τ) - dist1 y| ≤ |τ|`.
* `lonelyS_lip`: if `V` with shifts `s` is `δ`-lonely and `|s' - s| ≤ ε` on `V`, then `V` with
  shifts `s'` is `(δ - ε)`-lonely (pointwise loneliness function moves by at most `ε`).
* `lift_dist`: the pure real statement of Lemma L: if `c ≤ dist1 y < c + ε` and `c + 2ε ≤ 1/2`, then
  pushing `y` by `ε` away from the nearest integer gives `c + ε ≤ dist1`.
* `liftSh`, `lift_wit`, `lift_lip`: the shift function that pushes every runner with
  `dist1 (x0 u + sh u) < c + ε` by `ε` away from `0`; at the witness `x0` every runner is then at
  distance `≥ c + ε` and no phase moved by more than `ε`.
-/

open Finset LonelyNP

namespace ShiftedHardness

lemma dist1_add_le (y τ : ℝ) : dist1 (y + τ) ≤ dist1 y + |τ| := by
  calc dist1 (y + τ) ≤ |y + τ - ((round y : ℤ) : ℝ)| := dist1_le_sub _ _
    _ = |(y - ((round y : ℤ) : ℝ)) + τ| := by congr 1; ring
    _ ≤ |y - ((round y : ℤ) : ℝ)| + |τ| := abs_add_le _ _
    _ = dist1 y + |τ| := rfl

/-- `dist1` is `1`-Lipschitz. -/
lemma dist1_lip (y τ : ℝ) : |dist1 (y + τ) - dist1 y| ≤ |τ| := by
  have h1 := dist1_add_le y τ
  have h2 := dist1_add_le (y + τ) (-τ)
  rw [show y + τ + -τ = y by ring, abs_neg] at h2
  rw [abs_le]; constructor <;> linarith

/-- Moving every phase by at most `ε` lowers the loneliness level by at most `ε`. -/
lemma lonelyS_lip {V : Finset ℕ} {s s' : ℕ → ℝ} {δ ε : ℝ} (h : LonelyS V s δ)
    (hl : ∀ v ∈ V, |s' v - s v| ≤ ε) : LonelyS V s' (δ - ε) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, fun v hv => ?_⟩
  have h1 := dist1_add_le (t * v + s' v) (s v - s' v)
  rw [show t * v + s' v + (s v - s' v) = t * v + s v by ring, abs_sub_comm] at h1
  have := ht v hv
  have := hl v hv
  linarith

/-- Pushing `y` by `ε` away from the nearest integer (towards the side where it already lies). -/
noncomputable def sgnShift (y ε : ℝ) : ℝ := if 0 ≤ y - round y then ε else -ε

lemma abs_sgnShift (y ε : ℝ) (hε : 0 ≤ ε) : |sgnShift y ε| = ε := by
  unfold sgnShift
  split_ifs
  · exact abs_of_nonneg hε
  · rw [abs_neg]; exact abs_of_nonneg hε

/-- **Lemma L, pure real form.** -/
lemma lift_dist (y c ε : ℝ) (hε : 0 ≤ ε) (hcy : c ≤ dist1 y) (hy : dist1 y < c + ε)
    (hce : c + 2 * ε ≤ 1 / 2) : c + ε ≤ dist1 (y + sgnShift y ε) := by
  have hd : dist1 y = |y - ((round y : ℤ) : ℝ)| := rfl
  unfold sgnShift
  split_ifs with hp
  · have h1 : |y - ((round y : ℤ) : ℝ)| = y - round y := abs_of_nonneg hp
    have hdd : dist1 y = y - round y := by rw [hd, h1]
    have e : y + ε = ((round y : ℤ) : ℝ) + ((y - round y) + ε) := by ring
    rw [e, dist1_add_int_of_abs_le _ (by rw [abs_le]; constructor <;> linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · have hp' : y - round y < 0 := not_le.mp hp
    have h1 : |y - ((round y : ℤ) : ℝ)| = -(y - round y) := abs_of_neg hp'
    have hdd : dist1 y = -(y - round y) := by rw [hd, h1]
    have e : y + -ε = ((round y : ℤ) : ℝ) + ((y - round y) - ε) := by ring
    rw [e, dist1_add_int_of_abs_le _ (by rw [abs_le]; constructor <;> linarith),
      abs_of_nonpos (by linarith)]
    linarith

/-- The lifted shifts: every runner with `dist1 (x0 u + sh u) < c + ε` is pushed by `ε`. -/
noncomputable def liftSh (sh : ℕ → ℝ) (x0 c ε : ℝ) (u : ℕ) : ℝ :=
  if dist1 (x0 * u + sh u) < c + ε then sh u + sgnShift (x0 * u + sh u) ε else sh u

/-- **Lemma L (i):** at `x0` every runner of `U` is at distance `≥ c + ε`. -/
theorem lift_wit {U : Finset ℕ} {sh : ℕ → ℝ} {x0 c ε : ℝ} (hε : 0 ≤ ε)
    (hce : c + 2 * ε ≤ 1 / 2) (hw : ∀ u ∈ U, c ≤ dist1 (x0 * u + sh u)) :
    ∀ u ∈ U, c + ε ≤ dist1 (x0 * u + liftSh sh x0 c ε u) := by
  intro u hu
  unfold liftSh
  split_ifs with h
  · rw [← add_assoc]
    exact lift_dist _ c ε hε (hw u hu) h hce
  · exact not_lt.mp h

/-- **Lemma L (ii):** no phase moves by more than `ε`, hence `|f' - f| ≤ ε` pointwise. -/
theorem lift_lip (sh : ℕ → ℝ) (x0 c ε : ℝ) (hε : 0 ≤ ε) (u : ℕ) :
    |liftSh sh x0 c ε u - sh u| ≤ ε := by
  unfold liftSh
  split_ifs
  · rw [add_sub_cancel_left, abs_sgnShift _ _ hε]
  · rw [sub_self, abs_zero]; exact hε

end ShiftedHardness

import LRSpectrumFull.ShiftedHardness.ShiftPolCover
import LRSpectrumFull.ShiftedHardness2.ShiftLift

/-!
# Lemma A0 and the lifted anchor of Poliakova's configuration (two-sided delta)

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  A continuous-integration build of this file is pending (see the repository README).  Mathematical source: Lemma A0 of the paper (two-sided gap).

* `polA0` (Lemma A0): at `x0 = 1/(2M)` every runner of `polU M B` except the speeds `2`, `2M-2` and
  (only when `M-3` is a rephased speed `96 b`) the speed `M-3`, is at distance `≥ 3/(2M)`.
* `polShE M B ε`: the lifted shifts: `+ε` on speed `2`, `-ε` on speed `2M-2`, `-ε` on the speed `M-3`
  when it lies in `imgs RA B`; unchanged elsewhere.  (This is the Lemma L recipe of `ShiftLift`
  instantiated at the three active runners; the sign of the position at `x0` is `+1/M`, `-1/M`, `-1/M`.)
* `polShE_wit`: with `0 ≤ ε ≤ 1/(2M)` every runner is at distance `≥ 1/M + ε` at `x0`.
* `polShE_lip`: `|polShE - polSh| ≤ ε`.
-/

open Finset LonelyNP

namespace ShiftedHardness

lemma between_mul_e (m x e : ℝ) (hm : 0 < m) (h1 : e ≤ m * x) (h2 : m * x ≤ m - e) :
    e / m ≤ dist1 x := by
  apply ge_dist1_of_between
  · rw [div_le_iff₀ hm]; linarith
  · have e1 : 1 - e / m = (m - e) / m := by field_simp
    rw [e1, le_div_iff₀ hm]; linarith

lemma far3 (m x : ℝ) (hm : 0 < m) (h1 : 3 / 2 ≤ m * x) (h2 : m * x ≤ m - 3 / 2) :
    3 / (2 * m) ≤ dist1 x := by
  have h := between_mul_e m x (3 / 2) hm h1 h2
  have e : (3 / 2 : ℝ) / m = 3 / (2 * m) := by field_simp
  rwa [e] at h

lemma lift_ge (m x ε : ℝ) (hm : 0 < m) (h1 : 1 + m * ε ≤ m * x) (h2 : m * x ≤ m - (1 + m * ε)) :
    1 / m + ε ≤ dist1 x := by
  have h := between_mul_e m x (1 + m * ε) hm h1 h2
  have e : (1 + m * ε) / m = 1 / m + ε := by field_simp
  linarith

lemma mxs_pos (m w a ε : ℝ) :
    m * (1 / (2 * m) * w + (a + ε)) = m * (1 / (2 * m) * w + a) + m * ε := by ring

lemma mxs_neg (m w a ε : ℝ) :
    m * (1 / (2 * m) * w + (a + -ε)) = m * (1 / (2 * m) * w + a) - m * ε := by ring

/-- Lemma A0: the runners other than the three active ones are at distance `≥ 3/(2M)` at `1/(2M)`. -/
theorem polA0 {M : ℕ} {B : Finset ℕ} (hB : Adm M B) {v : ℕ} (hv : v ∈ polU M B) (h2 : v ≠ 2)
    (ht : v ≠ 2 * M - 2) (hm : ¬ (v = M - 3 ∧ v ∈ imgs RA B)) :
    3 / (2 * (M : ℝ)) ≤ dist1 (1 / (2 * (M : ℝ)) * (v : ℝ) + polSh M B v) := by
  have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hB.hM
  have hMpos : (0 : ℝ) < M := by linarith
  rcases mem_polU_cases hv with ⟨j, hj1, hj2, hn, rfl⟩ | ⟨c, hc, b, hb, rfl⟩ |
    ⟨c, hc, b, hb, rfl⟩ | ⟨c, hc, b, hb, rfl⟩
  · have hj3 : 2 ≤ j ∧ j + 2 ≤ M := by omega
    rw [polSh_base hB hn]
    have e := mx_base (M : ℝ) (((2 * j : ℕ)) : ℝ) hMpos
    have hc2 : ((2 * j : ℕ) : ℝ) = 2 * (j : ℝ) := by push_cast; ring
    have hj2' : (j : ℝ) ≥ 2 := by exact_mod_cast hj3.1
    have hj3' : (j : ℝ) + 2 ≤ M := by exact_mod_cast hj3.2
    refine far3 _ _ hMpos ?_ ?_ <;> linarith
  · have hbb := hB.big b hb
    have hb0 := hB.pos b hb
    have hc96 : c ≤ 96 := by
      simp only [RA, Finset.mem_insert, Finset.mem_singleton] at hc; omega
    have hcb : c * b ≤ 96 * b := Nat.mul_le_mul_right b hc96
    have hmem : c * b ∈ imgs RA B := mem_imgs.2 ⟨c, hc, b, hb, rfl⟩
    have hne : c * b ≠ M - 3 := fun h => hm ⟨h, hmem⟩
    have h4 : c * b + 4 ≤ M := by omega
    have h4' : ((c * b : ℕ) : ℝ) + 4 ≤ M := by exact_mod_cast h4
    rw [polSh_RA hc hb]
    have e := mx_A (M : ℝ) (((c * b : ℕ)) : ℝ) hMpos
    have h0 : (0 : ℝ) ≤ ((c * b : ℕ) : ℝ) := Nat.cast_nonneg _
    refine far3 _ _ hMpos ?_ ?_ <;> linarith
  · have hbb := hB.big b hb
    have hb0 := hB.pos b hb
    have hc64 : 16 ≤ c ∧ c ≤ 64 := by
      simp only [RB, Finset.mem_insert, Finset.mem_singleton] at hc; omega
    have hcb : c * b ≤ 64 * b := Nat.mul_le_mul_right b hc64.2
    have hcb' : 16 * 1 ≤ c * b := Nat.mul_le_mul hc64.1 (by omega)
    have h1 : 16 ≤ ((c * b : ℕ) : ℝ) := by exact_mod_cast (by omega : 16 ≤ c * b)
    have h2' : ((c * b : ℕ) : ℝ) ≤ 64 * (b : ℝ) := by exact_mod_cast hcb
    have hbR : (96 : ℝ) * b + 3 ≤ M := by exact_mod_cast hbb
    rw [polSh_RB hB hc hb]
    have e := mx_B (M : ℝ) (((c * b : ℕ)) : ℝ) hMpos
    refine far3 _ _ hMpos ?_ ?_ <;> linarith
  · have hbb := hB.big b hb
    have hb0 := hB.pos b hb
    have hc9 : 3 ≤ c ∧ c ≤ 9 := by
      simp only [RC, Finset.mem_insert, Finset.mem_singleton] at hc; omega
    have hcb : c * b ≤ 9 * b := Nat.mul_le_mul_right b hc9.2
    have hcb' : 3 * 1 ≤ c * b := Nat.mul_le_mul hc9.1 (by omega)
    have h1 : 3 ≤ ((c * b : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ c * b)
    have h2' : ((c * b : ℕ) : ℝ) ≤ 9 * (b : ℝ) := by exact_mod_cast hcb
    have hbR : (96 : ℝ) * b + 3 ≤ M := by exact_mod_cast hbb
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb0
    rw [polSh_RC hB hc hb]
    have e := mx_C (M : ℝ) (((c * b : ℕ)) : ℝ) hMpos
    refine far3 _ _ hMpos ?_ ?_ <;> linarith

/-! ### The lifted shifts -/

/-- The lifted anchor shifts. -/
noncomputable def polShE (M : ℕ) (B : Finset ℕ) (ε : ℝ) (v : ℕ) : ℝ :=
  polSh M B v + (if v = 2 then ε else if v = 2 * M - 2 then -ε
    else if v = M - 3 ∧ v ∈ imgs RA B then -ε else 0)

lemma polShE_of_two {M : ℕ} {B : Finset ℕ} {ε : ℝ} {v : ℕ} (h : v = 2) :
    polShE M B ε v = polSh M B v + ε := by
  unfold polShE; rw [if_pos h]

lemma polShE_of_top {M : ℕ} {B : Finset ℕ} {ε : ℝ} {v : ℕ} (h2 : v ≠ 2) (h : v = 2 * M - 2) :
    polShE M B ε v = polSh M B v + -ε := by
  unfold polShE; rw [if_neg h2, if_pos h]

lemma polShE_of_mid {M : ℕ} {B : Finset ℕ} {ε : ℝ} {v : ℕ} (h2 : v ≠ 2) (ht : v ≠ 2 * M - 2)
    (h : v = M - 3 ∧ v ∈ imgs RA B) : polShE M B ε v = polSh M B v + -ε := by
  unfold polShE; rw [if_neg h2, if_neg ht, if_pos h]

lemma polShE_none {M : ℕ} {B : Finset ℕ} {ε : ℝ} {v : ℕ} (h2 : v ≠ 2) (ht : v ≠ 2 * M - 2)
    (h : ¬ (v = M - 3 ∧ v ∈ imgs RA B)) : polShE M B ε v = polSh M B v := by
  unfold polShE; rw [if_neg h2, if_neg ht, if_neg h, add_zero]

theorem polShE_lip (M : ℕ) (B : Finset ℕ) {ε : ℝ} (hε : 0 ≤ ε) (v : ℕ) :
    |polShE M B ε v - polSh M B v| ≤ ε := by
  unfold polShE
  rw [add_sub_cancel_left]
  split_ifs
  · exact (abs_of_nonneg hε).le
  · rw [abs_neg]; exact (abs_of_nonneg hε).le
  · rw [abs_neg]; exact (abs_of_nonneg hε).le
  · rw [abs_zero]; exact hε

/-- Speeds `2` and `2M-2` of `polU` have shift `0`. -/
lemma polSh_zero {M : ℕ} {B : Finset ℕ} (hB : Adm M B) {v : ℕ} (hv : v ∈ polU M B)
    (h : v = 2 ∨ v = 2 * M - 2) : polSh M B v = 0 := by
  have hM := hB.hM
  rcases mem_polU_cases hv with ⟨j, hj1, hj2, hn, rfl⟩ | ⟨c, hc, b, hb, rfl⟩ |
    ⟨c, hc, b, hb, rfl⟩ | ⟨c, hc, b, hb, rfl⟩
  · exact polSh_base hB hn
  all_goals
    exfalso
    have hbb := hB.big b hb
    have hb0 := hB.pos b hb
    have hc' : 3 ≤ c ∧ c ≤ 96 := by
      simp only [RA, RB, RC, Finset.mem_insert, Finset.mem_singleton] at hc; omega
    have h1 : c * b ≤ 96 * b := Nat.mul_le_mul_right b hc'.2
    have h2 : 3 * 1 ≤ c * b := Nat.mul_le_mul hc'.1 (by omega)
    omega

/-- **Lifted witness.** With `0 ≤ ε ≤ 1/(2M)` every runner of the lifted anchor is at distance
`≥ 1/M + ε` at `x0 = 1/(2M)`. -/
theorem polShE_wit {M : ℕ} {B : Finset ℕ} (hB : Adm M B) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / (2 * (M : ℝ))) :
    ∀ v ∈ polU M B, 1 / (M : ℝ) + ε ≤
      dist1 (1 / (2 * (M : ℝ)) * (v : ℝ) + polShE M B ε v) := by
  intro v hv
  have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hB.hM
  have hMpos : (0 : ℝ) < M := by linarith
  have hεm : (M : ℝ) * ε ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hε hMpos.le
    have e : (M : ℝ) * (1 / (2 * (M : ℝ))) = 1 / 2 := by field_simp
    linarith
  have hM := hB.hM
  by_cases h2 : v = 2
  · have h0 := polSh_zero hB hv (Or.inl h2)
    rw [polShE_of_two h2, h0]
    have hv2 : (v : ℝ) = 2 := by exact_mod_cast h2
    have e1 := mxs_pos (M : ℝ) (v : ℝ) 0 ε
    have e0 := mx_base (M : ℝ) (v : ℝ) hMpos
    refine lift_ge _ _ _ hMpos ?_ ?_ <;> linarith
  by_cases ht : v = 2 * M - 2
  · have h0 := polSh_zero hB hv (Or.inr ht)
    rw [polShE_of_top h2 ht, h0]
    have hv2 : (v : ℝ) + 2 = 2 * M := by exact_mod_cast (by omega : v + 2 = 2 * M)
    have e1 := mxs_neg (M : ℝ) (v : ℝ) 0 ε
    have e0 := mx_base (M : ℝ) (v : ℝ) hMpos
    refine lift_ge _ _ _ hMpos ?_ ?_ <;> linarith
  by_cases hm : v = M - 3 ∧ v ∈ imgs RA B
  · obtain ⟨c, hc, b, hb, he⟩ := mem_imgs.1 hm.2
    have hsh : polSh M B v = (1 + 1 / (M : ℝ)) / 2 := by
      rw [← he]; exact polSh_RA hc hb
    rw [polShE_of_mid h2 ht hm, hsh]
    have hbb := hB.big b hb
    have hb0 := hB.pos b hb
    have hc96 : c ≤ 96 := by
      simp only [RA, Finset.mem_insert, Finset.mem_singleton] at hc; omega
    have hcb : c * b ≤ 96 * b := Nat.mul_le_mul_right b hc96
    have hv3 : (v : ℝ) + 3 = M := by exact_mod_cast (by omega : v + 3 = M)
    have e1 := mxs_neg (M : ℝ) (v : ℝ) ((1 + 1 / (M : ℝ)) / 2) ε
    have e0 := mx_A (M : ℝ) (v : ℝ) hMpos
    refine lift_ge _ _ _ hMpos ?_ ?_ <;> linarith
  · rw [polShE_none h2 ht hm]
    have h3 := polA0 hB hv h2 ht hm
    have e : 3 / (2 * (M : ℝ)) = 1 / (M : ℝ) + 1 / (2 * (M : ℝ)) := by field_simp; ring
    linarith

end ShiftedHardness

import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.ShiftedHardness.ShiftPol
import LRSpectrumFull.ShiftedGap.Defs

/-!
# Good multiples (Lemma D, step (i)): at least a quarter of the decoder indices are far from `ℤ`

Seat LEAN_S1, 2026-12-26.  STATUS: written, NOT compiled.

Lean-cheap replacement for the window analysis of the report.  For `ρ' ≤ dist1 u` there is a step
`m ≤ K` with `2η ≤ dist1 (m u)` (`exists_mult`, `m = ⌈2η / dist1 u⌉`).  Then `k` and `k + m` are never both
`η`-bad (triangle inequality), so a bad set `B ⊂ [0,J)` satisfies `2 |B| ≤ J + m` (`good_card`: `B` and
`B + m` are disjoint inside `[0, J+m)`).  Hence `J ≤ 4 · #good` once `2K ≤ J` (`many_good`).
-/

open Finset LonelyNP

namespace ShiftedGap

lemma card_filter_split {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun a => ¬ p a)).card = s.card := by
  first
  | exact Finset.filter_card_add_filter_neg_card_eq_card p
  | exact Finset.card_filter_add_card_filter_not p
  | (rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_neg s s p),
      Finset.filter_union_filter_neg_eq])

lemma exists_mult (η ρ' : ℝ) (K : ℕ) (hη : 0 < η) (hη8 : η ≤ 1 / 8) (hρ : 0 < ρ')
    (hK : 2 * η ≤ K * ρ') (u : ℝ) (hu : ρ' ≤ dist1 u) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ K ∧ 2 * η ≤ dist1 ((m : ℝ) * u) := by
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = u - round u := ⟨_, rfl⟩
  have hd : dist1 u = |z| := by rw [hz]; rfl
  have hz2 : |z| ≤ 1 / 2 := by rw [hz]; exact abs_sub_round u
  have hρd : ρ' ≤ |z| := by rw [← hd]; exact hu
  have hdpos : 0 < |z| := lt_of_lt_of_le hρ hρd
  have hzne : |z| ≠ 0 := hdpos.ne'
  have hq : 2 * η / |z| ≤ K := by
    rw [div_le_iff₀ hdpos]
    have := mul_le_mul_of_nonneg_left hρd (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
    linarith
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = ⌈2 * η / |z|⌉₊ := ⟨_, rfl⟩
  have h_lo : 2 * η / |z| ≤ m := by rw [hmdef]; exact Nat.le_ceil _
  have h_hi : (m : ℝ) < 2 * η / |z| + 1 := by
    rw [hmdef]; exact Nat.ceil_lt_add_one (div_nonneg (by linarith) hdpos.le)
  have hm1 : 1 ≤ m := by
    rw [hmdef]; exact Nat.ceil_pos.2 (div_pos (by linarith) hdpos)
  have hmK : m ≤ K := by rw [hmdef]; exact Nat.ceil_le.2 hq
  refine ⟨m, hm1, hmK, ?_⟩
  have hlo : 2 * η ≤ m * |z| := by rw [div_le_iff₀ hdpos] at h_lo; exact h_lo
  have hhi : (m : ℝ) * |z| < 2 * η + |z| := by
    have h1 := mul_lt_mul_of_pos_right h_hi hdpos
    calc (m : ℝ) * |z| < (2 * η / |z| + 1) * |z| := h1
      _ = 2 * η + |z| := by field_simp
  have e : (m : ℝ) * u = ((((m : ℤ) * round u : ℤ)) : ℝ) + (m : ℝ) * z := by
    rw [hz]; push_cast; ring
  have h1 : dist1 ((m : ℝ) * u) = dist1 ((m : ℝ) * |z|) := by
    rw [e, ShiftedHardness.dist1_int_add]
    rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, mul_neg, dist1_neg]
  have hfr : Int.fract ((m : ℝ) * |z|) = (m : ℝ) * |z| :=
    Int.fract_eq_self.2 ⟨by positivity, by linarith⟩
  rw [h1, dist1_eq_min, hfr, le_min_iff]
  constructor <;> linarith

/-- `B` and `B + m` are disjoint (no `i` with `B i ∧ B (i+m)`), so `2 |B ∩ [0,J)| ≤ J + m`. -/
lemma good_card (B : ℕ → Prop) [DecidablePred B] (J m : ℕ) (hnot : ∀ i, ¬ (B i ∧ B (i + m))) :
    2 * ((Finset.range J).filter B).card ≤ J + m := by
  set Bs := (Finset.range J).filter B with hBs
  have hdisj : Disjoint Bs (Bs.image (· + m)) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    obtain ⟨k', hk'1, hk'2⟩ := Finset.mem_image.1 hk'
    have h1 := (Finset.mem_filter.1 hk'1).2
    have h2 := (Finset.mem_filter.1 hk).2
    exact hnot k' ⟨h1, by rw [hk'2]; exact h2⟩
  have hsub : Bs ∪ Bs.image (· + m) ⊆ Finset.range (J + m) := by
    intro k hk
    rcases Finset.mem_union.1 hk with h | h
    · have := Finset.mem_range.1 (Finset.mem_filter.1 h).1
      exact Finset.mem_range.2 (by omega)
    · obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 h
      have := Finset.mem_range.1 (Finset.mem_filter.1 hk').1
      exact Finset.mem_range.2 (by omega)
  have hc := Finset.card_le_card hsub
  rw [(Finset.card_union_eq_card_add_card).2 hdisj,
    Finset.card_image_of_injective _ (add_left_injective m), Finset.card_range] at hc
  omega

/-- At least a quarter of the indices `i < J` have `dist1 ((k0 + i) u) ≥ η`. -/
lemma many_good (η ρ' : ℝ) (K J : ℕ) (hη : 0 < η) (hη8 : η ≤ 1 / 8) (hρ : 0 < ρ')
    (hK : 2 * η ≤ K * ρ') (hJ : 2 * K ≤ J) (u : ℝ) (hu : ρ' ≤ dist1 u) (k0 : ℕ) :
    J ≤ 4 * ((Finset.range J).filter
      (fun i => ¬ dist1 (((k0 + i : ℕ) : ℝ) * u) < η)).card := by
  obtain ⟨m, hm1, hmK, hm2⟩ := exists_mult η ρ' K hη hη8 hρ hK u hu
  have hnot : ∀ i, ¬ (dist1 (((k0 + i : ℕ) : ℝ) * u) < η ∧
      dist1 (((k0 + (i + m) : ℕ) : ℝ) * u) < η) := by
    rintro i ⟨h1, h2⟩
    have e : (m : ℝ) * u = (((k0 + (i + m) : ℕ) : ℝ) * u) + (-(((k0 + i : ℕ) : ℝ) * u)) := by
      push_cast; ring
    have h3 := dist1_add_le (((k0 + (i + m) : ℕ) : ℝ) * u) (-(((k0 + i : ℕ) : ℝ) * u))
    rw [← e, dist1_neg] at h3
    linarith
  have hcard : 2 * ((Finset.range J).filter
      (fun i => dist1 (((k0 + i : ℕ) : ℝ) * u) < η)).card ≤ J + m :=
    good_card (fun i => dist1 (((k0 + i : ℕ) : ℝ) * u) < η) J m hnot
  have hsplit : ((Finset.range J).filter (fun i => dist1 (((k0 + i : ℕ) : ℝ) * u) < η)).card +
      ((Finset.range J).filter (fun i => ¬ dist1 (((k0 + i : ℕ) : ℝ) * u) < η)).card = J :=
    (card_filter_split (Finset.range J) (fun i => dist1 (((k0 + i : ℕ) : ℝ) * u) < η)).trans
      (Finset.card_range J)
  omega

/-- The same count over `Fin J`. -/
lemma card_fin_filter (J : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (Fin J)).filter (fun i => P i.val)).card =
      ((Finset.range J).filter P).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun i => if P i then 1 else 0) J

end ShiftedGap

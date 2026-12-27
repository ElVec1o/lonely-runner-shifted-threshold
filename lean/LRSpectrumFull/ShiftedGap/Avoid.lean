import Mathlib

/-!
# Counting lemma for the decoder (Lemma D, steps (iii)-(iv)): the probabilistic argument without probability

Seat LEAN_S1, 2026-12-26.  STATUS: written, NOT compiled.

Averaging over all tuples `φ : ι → A` of grid indices.  For a cell `c`, the tuples that leave `c` uncovered
form the box `∏_i {j ∈ A | ¬ cov i c j}`, of size `∏_i (|A| - |cov-set|)`.  If every cell has `≥ g`
"good" indices at which `≥ 4` choices cover it, the box has at most `(a-4)^g a^(n-g)` tuples
(`a = |A|`, `n = |ι|`).  If `|U| (a-4)^g a^(n-g) < a^n`, some tuple covers all cells (pigeonhole on the
union of the boxes).  No measure theory, no derandomisation: existence only, which is all the semantic
statement needs (a PTime version needs the pessimistic-estimator version, see MISSING.md).
-/

open Finset

namespace ShiftedGap

lemma card_filter_split' {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun a => ¬ p a)).card = s.card := by
  first
  | exact Finset.filter_card_add_filter_neg_card_eq_card p
  | exact Finset.card_filter_add_card_filter_not p
  | (rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_neg s s p),
      Finset.filter_union_filter_neg_eq])

theorem exists_avoiding {ι α : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ℕ) (U : Finset α)
    (cov : ι → α → ℕ → Prop) [∀ i c, DecidablePred (cov i c)] (good : α → Finset ι) (g : ℕ)
    (hg : ∀ c ∈ U, g ≤ (good c).card)
    (h4 : ∀ c ∈ U, ∀ i ∈ good c, 4 ≤ (A.filter (cov i c)).card)
    (hnum : U.card * ((A.card - 4) ^ g * A.card ^ (Fintype.card ι - g)) < A.card ^ Fintype.card ι) :
    ∃ φ : ι → ℕ, (∀ i, φ i ∈ A) ∧ ∀ c ∈ U, ∃ i, cov i c (φ i) := by
  classical
  by_contra hcon
  push_neg at hcon
  set T : Finset (ι → ℕ) := Fintype.piFinset (fun _ => A) with hT
  set bad : α → Finset (ι → ℕ) :=
    fun c => Fintype.piFinset (fun i => A.filter (fun j => ¬ cov i c j)) with hbad_def
  have hsub : T ⊆ U.biUnion bad := by
    intro φ hφ
    have hφA : ∀ i, φ i ∈ A := Fintype.mem_piFinset.1 hφ
    obtain ⟨c, hc, hcc⟩ := hcon φ hφA
    exact Finset.mem_biUnion.2 ⟨c, hc,
      Fintype.mem_piFinset.2 (fun i => Finset.mem_filter.2 ⟨hφA i, hcc i⟩)⟩
  have hbad : ∀ c ∈ U, (bad c).card ≤ (A.card - 4) ^ g * A.card ^ (Fintype.card ι - g) := by
    intro c hc
    have hex : ∃ t ⊆ good c, t.card = g := by
      first
      | exact Finset.exists_subset_card_eq (hg c hc)
      | exact Finset.exists_smaller_set _ _ (hg c hc)
    obtain ⟨t, hts, htc⟩ := hex
    show (Fintype.piFinset (fun i => A.filter (fun j => ¬ cov i c j))).card ≤ _
    rw [Fintype.card_piFinset]
    have hprod : ∏ i, (A.filter (fun j => ¬ cov i c j)).card =
        (∏ i ∈ Finset.univ \ t, (A.filter (fun j => ¬ cov i c j)).card) *
          ∏ i ∈ t, (A.filter (fun j => ¬ cov i c j)).card :=
      (Finset.prod_sdiff (Finset.subset_univ t)).symm
    have hA1 : ∏ i ∈ t, (A.filter (fun j => ¬ cov i c j)).card ≤ (A.card - 4) ^ t.card := by
      apply Finset.prod_le_pow_card
      intro i hi
      have h1 := card_filter_split' A (cov i c)
      have h2 := h4 c hc i (hts hi)
      omega
    have hA2 : ∏ i ∈ Finset.univ \ t, (A.filter (fun j => ¬ cov i c j)).card ≤
        A.card ^ (Finset.univ \ t).card := by
      apply Finset.prod_le_pow_card
      intro i _
      exact Finset.card_filter_le _ _
    have hcd : (Finset.univ \ t).card = Fintype.card ι - g := by
      first
      | (rw [Finset.card_univ_diff, htc])
      | (rw [Finset.card_sdiff (Finset.subset_univ t), Finset.card_univ, htc])
    rw [hprod]
    rw [htc] at hA1
    rw [hcd] at hA2
    calc _ ≤ A.card ^ (Fintype.card ι - g) * (A.card - 4) ^ g := Nat.mul_le_mul hA2 hA1
      _ = _ := mul_comm _ _
  have hcardle : T.card ≤ ∑ c ∈ U, (bad c).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum : ∑ c ∈ U, (bad c).card ≤
      U.card * ((A.card - 4) ^ g * A.card ^ (Fintype.card ι - g)) := by
    calc ∑ c ∈ U, (bad c).card ≤ ∑ c ∈ U, ((A.card - 4) ^ g * A.card ^ (Fintype.card ι - g)) :=
          Finset.sum_le_sum hbad
      _ = U.card * ((A.card - 4) ^ g * A.card ^ (Fintype.card ι - g)) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hTcard : T.card = A.card ^ Fintype.card ι := by
    rw [hT, Fintype.card_piFinset]
    simp
  have h1 : T.card < T.card :=
    calc T.card ≤ ∑ c ∈ U, (bad c).card := hcardle
      _ ≤ U.card * ((A.card - 4) ^ g * A.card ^ (Fintype.card ι - g)) := hsum
      _ < A.card ^ Fintype.card ι := hnum
      _ = T.card := hTcard.symm
  exact lt_irrefl _ h1

/-- Numerical comparison: replace the exact size `a = |A| ≤ G` by the grid size `G`. -/
lemma num_mono (U g n a G : ℕ) (hgn : g ≤ n) (haG : a ≤ G) (ha : 0 < a)
    (h : U * (G - 4) ^ g < G ^ g) :
    U * ((a - 4) ^ g * a ^ (n - g)) < a ^ n := by
  have hGpos : 0 < G := lt_of_lt_of_le ha haG
  have hkey : (a - 4) * G ≤ (G - 4) * a := by
    rcases le_or_gt 4 a with h4 | h4
    · have hG4 : 4 ≤ G := h4.trans haG
      zify [h4, hG4]
      nlinarith [haG]
    · have : a - 4 = 0 := by omega
      rw [this, zero_mul]
      exact Nat.zero_le _
  have h1 : (a - 4) ^ g * G ^ g ≤ (G - 4) ^ g * a ^ g := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hkey g
  have h2 : U * (a - 4) ^ g < a ^ g := by
    have h3 : G ^ g * (U * (a - 4) ^ g) < G ^ g * a ^ g := by
      calc G ^ g * (U * (a - 4) ^ g) = U * ((a - 4) ^ g * G ^ g) := by ring
        _ ≤ U * ((G - 4) ^ g * a ^ g) := Nat.mul_le_mul le_rfl h1
        _ = (U * (G - 4) ^ g) * a ^ g := by ring
        _ < G ^ g * a ^ g := mul_lt_mul_of_pos_right h (pow_pos ha g)
    exact lt_of_mul_lt_mul_left h3 (Nat.zero_le _)
  calc U * ((a - 4) ^ g * a ^ (n - g)) = (U * (a - 4) ^ g) * a ^ (n - g) := by ring
    _ < a ^ g * a ^ (n - g) := mul_lt_mul_of_pos_right h2 (pow_pos ha _)
    _ = a ^ n := by rw [← pow_add]; congr 1; omega

end ShiftedGap

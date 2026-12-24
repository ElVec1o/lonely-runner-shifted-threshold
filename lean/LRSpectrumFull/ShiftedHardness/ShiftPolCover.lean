import LRSpectrumFull.ShiftedHardness.ShiftPol
import LRSpectrumFull.ShiftedHardness.ShiftPolPin

/-!
# Poliakova's configuration: witness, cover, cardinality, exact value

Written and checked with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  A continuous-integration build of this file is pending (see the repository README).

* `pol_wit` (R1): at the time `t = 1/(2M)` every runner of `polU M B` is at distance `≥ 1/M`.
  Assumes `Adm M B` only (`96 b + 3 ≤ M` for `b ∈ B`).
* `pol_cover`: for every real `x` some runner is at distance `≤ 1/M` (Dirichlet + the NON-STRICT case
  table `core` with margin `g = 0`; this is a separate lemma from the strict `pol_robust`).
* `pol_card`: `|polU M B| = M - 1 - |B|`.
* `pol_isML`: `IsMLS (polU M B) (polSh M B) (1/M)`.
* `poliakova_counterexample`: for `n ≥ 97` there are `n` positive speeds with real shifts that are never
  `1/(n+1)`-lonely (Poliakova's theorem for `n ≥ 97`, restricted to `B = {1}`).
* `pol_robust_8`: R2 stated with `0 ≤ η ≤ 1/(8M)`, a corollary of `pol_robust`.
-/

open Finset LonelyNP

namespace ShiftedHardness

/-! ### Real-analytic helpers -/

lemma ge_dist1_of_between (δ x : ℝ) (h1 : δ ≤ x) (h2 : x ≤ 1 - δ) : δ ≤ dist1 x := by
  unfold dist1
  rcases le_or_gt (round x) 0 with hk | hk
  · have hk' : ((round x : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hk
    exact h1.trans ((by linarith : x ≤ x - round x).trans (le_abs_self _))
  · have hk1 : (1 : ℤ) ≤ round x := by omega
    have hk' : (1 : ℝ) ≤ ((round x : ℤ) : ℝ) := by exact_mod_cast hk1
    have : δ ≤ -(x - round x) := by linarith
    exact this.trans (neg_le_abs _)

lemma between_mul (m x : ℝ) (hm : 0 < m) (h1 : 1 ≤ m * x) (h2 : m * x ≤ m - 1) :
    1 / m ≤ dist1 x := by
  apply ge_dist1_of_between
  · rw [div_le_iff₀ hm]; linarith
  · have hinv : m * (1 / m) = 1 := by field_simp
    by_contra hlt
    push_neg at hlt
    have := mul_lt_mul_of_pos_left hlt hm
    nlinarith [hinv]

lemma mx_A (m w : ℝ) (hm : 0 < m) :
    m * (1 / (2 * m) * w + (1 + 1 / m) / 2) = w / 2 + (m + 1) / 2 := by
  have : m ≠ 0 := hm.ne'
  first | (field_simp; ring) | field_simp

lemma mx_B (m w : ℝ) (hm : 0 < m) : m * (1 / (2 * m) * w + -(1 / m)) = w / 2 - 1 := by
  have : m ≠ 0 := hm.ne'
  first | (field_simp; ring) | field_simp

lemma mx_C (m w : ℝ) (hm : 0 < m) : m * (1 / (2 * m) * w + 1 / 4) = w / 2 + m / 4 := by
  have : m ≠ 0 := hm.ne'
  first | (field_simp; ring) | field_simp

lemma mx_base (m w : ℝ) (hm : 0 < m) : m * (1 / (2 * m) * w + 0) = w / 2 := by
  have : m ≠ 0 := hm.ne'
  first | (field_simp; ring) | field_simp

lemma C11_pos {c : ℕ} (hc : c ∈ C11) : 0 < c := by
  simp only [C11, Finset.mem_insert, Finset.mem_singleton] at hc
  omega

/-! ### R1: the explicit witness -/

theorem pol_wit {M : ℕ} {B : Finset ℕ} (hB : Adm M B) :
    ∀ v ∈ polU M B, 1 / (M : ℝ) ≤ dist1 (1 / (2 * (M : ℝ)) * (v : ℝ) + polSh M B v) := by
  intro v hv
  have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hB.hM
  have hMpos : (0 : ℝ) < M := by linarith
  rcases mem_polU_cases hv with ⟨j, hj1, hj2, hn, rfl⟩ | ⟨c, hc, b, hb, rfl⟩ |
    ⟨c, hc, b, hb, rfl⟩ | ⟨c, hc, b, hb, rfl⟩
  · rw [polSh_base hB hn]
    have e := mx_base (M : ℝ) (((2 * j : ℕ)) : ℝ) hMpos
    have hc2 : ((2 * j : ℕ) : ℝ) = 2 * (j : ℝ) := by push_cast; ring
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hj2' : (j : ℝ) + 1 ≤ M := by exact_mod_cast (show j + 1 ≤ M by omega)
    refine between_mul _ _ hMpos ?_ ?_ <;> linarith
  · have hbb := hB.big b hb
    have hb0 := hB.pos b hb
    have hbR : (96 : ℝ) * b + 3 ≤ M := by exact_mod_cast hbb
    have hb1' : 1 ≤ b := by omega
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb1'
    have hc96 : c ≤ 96 := by
      simp only [RA, Finset.mem_insert, Finset.mem_singleton] at hc; omega
    have hcR : (c : ℝ) ≤ 96 := by exact_mod_cast hc96
    have hw : (c : ℝ) * b ≤ 96 * b := by nlinarith
    have hw0 : (0 : ℝ) ≤ (c : ℝ) * b := by positivity
    rw [polSh_RA hc hb]
    have e := mx_A (M : ℝ) (((c * b : ℕ)) : ℝ) hMpos
    have hcast : ((c * b : ℕ) : ℝ) = (c : ℝ) * b := by push_cast; ring
    refine between_mul _ _ hMpos ?_ ?_ <;> linarith
  · have hbb := hB.big b hb
    have hb0 := hB.pos b hb
    have hbR : (96 : ℝ) * b + 3 ≤ M := by exact_mod_cast hbb
    have hb1' : 1 ≤ b := by omega
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb1'
    have hc64 : c ≤ 64 ∧ 16 ≤ c := by
      simp only [RB, Finset.mem_insert, Finset.mem_singleton] at hc; omega
    have hcR : (c : ℝ) ≤ 64 := by exact_mod_cast hc64.1
    have hcR' : (16 : ℝ) ≤ c := by exact_mod_cast hc64.2
    have hw : (c : ℝ) * b ≤ 64 * b := by nlinarith
    have hw0 : (16 : ℝ) ≤ (c : ℝ) * b := by nlinarith
    rw [polSh_RB hB hc hb]
    have e := mx_B (M : ℝ) (((c * b : ℕ)) : ℝ) hMpos
    have hcast : ((c * b : ℕ) : ℝ) = (c : ℝ) * b := by push_cast; ring
    refine between_mul _ _ hMpos ?_ ?_ <;> linarith
  · have hbb := hB.big b hb
    have hb0 := hB.pos b hb
    have hbR : (96 : ℝ) * b + 3 ≤ M := by exact_mod_cast hbb
    have hb1' : 1 ≤ b := by omega
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb1'
    have hc9 : c ≤ 9 := by
      simp only [RC, Finset.mem_insert, Finset.mem_singleton] at hc; omega
    have hcR : (c : ℝ) ≤ 9 := by exact_mod_cast hc9
    have hw : (c : ℝ) * b ≤ 9 * b := by nlinarith
    have hw0 : (0 : ℝ) ≤ (c : ℝ) * b := by positivity
    rw [polSh_RC hB hc hb]
    have e := mx_C (M : ℝ) (((c * b : ℕ)) : ℝ) hMpos
    have hcast : ((c * b : ℕ) : ℝ) = (c : ℝ) * b := by push_cast; ring
    refine between_mul _ _ hMpos ?_ ?_ <;> linarith

/-! ### The cover (non-strict) -/

/-- The minimal-counterexample step with `≤` and margin `0` (non-strict case table). -/
lemma cover_aux {M : ℕ} {B : Finset ℕ} (hB : Adm M B) {x : ℝ}
    (hex : ∃ j, 1 ≤ j ∧ j ≤ M - 1 ∧ dist1 ((j : ℝ) * (2 * x)) ≤ 1 / (M : ℝ)) :
    ∃ v ∈ polU M B, dist1 (x * v + polSh M B v) ≤ 1 / (M : ℝ) := by
  classical
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (by have := hB.hM; omega)
  have hM0 : (0 : ℝ) < 1 / (M : ℝ) := one_div_pos.2 hMpos
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  have hmin : ∀ i, i < Nat.find hex →
      ¬ (1 ≤ i ∧ i ≤ M - 1 ∧ dist1 ((i : ℝ) * (2 * x)) ≤ 1 / (M : ℝ)) :=
    fun i hi => Nat.find_min hex hi
  set j0 := Nat.find hex with hj0
  by_cases hA : 2 * j0 ∈ imgs C9 B
  · obtain ⟨b, hb, c, hc, j', hj'1, hj'lt, hx1, hx2⟩ := affected_split j0 h1 hA x
    have hfar : 1 / (M : ℝ) < dist1 ((j' : ℝ) * (2 * x)) := by
      by_contra hcon
      exact hmin j' hj'lt ⟨hj'1, by omega, not_lt.mp hcon⟩
    have hyd : dist1 ((c : ℝ) * ((b : ℝ) * x)) ≤ 1 / (M : ℝ) := by rw [hx1]; exact h3
    have hodd : Odd (round ((c : ℝ) * ((b : ℝ) * x))) :=
      odd_round _ (by rw [hx2]; linarith)
    have hnear := core (1 / (M : ℝ)) 0 ((b : ℝ) * x) c hc le_rfl (by linarith) hodd
      (by linarith)
    obtain ⟨v, hv, hd⟩ := near_runner hB hb x _ hnear
    exact ⟨v, hv, by linarith⟩
  · refine ⟨2 * j0, mem_polU_base h1 h2 hA, ?_⟩
    rw [polSh_base hB hA,
      show x * ((2 * j0 : ℕ) : ℝ) + 0 = (j0 : ℝ) * (2 * x) by push_cast; ring]
    exact h3

/-- **The cover.**  Every time has a runner of `polU M B` within `1/M` of an integer. -/
theorem pol_cover {M : ℕ} {B : Finset ℕ} (hB : Adm M B) (x : ℝ) :
    ∃ u ∈ polU M B, dist1 (x * u + polSh M B u) ≤ 1 / (M : ℝ) := by
  have hM := hB.hM
  obtain ⟨s, k, hk0, hka, hk⟩ := Real.exists_int_int_abs_mul_sub_le (2 * x) (n := M - 1)
    (by omega)
  obtain ⟨kn, rfl⟩ : ∃ kn : ℕ, k = kn := ⟨k.toNat, (Int.toNat_of_nonneg hk0.le).symm⟩
  apply cover_aux hB
  refine ⟨kn, by omega, by omega, ?_⟩
  have e : (((M - 1 : ℕ) : ℝ) + 1) = M := by
    rw [Nat.cast_sub (by omega : 1 ≤ M)]; push_cast; ring
  simp only [Int.cast_natCast] at hk
  rw [e] at hk
  exact (dist1_le_sub _ s).trans hk

/-! ### Cardinality -/

lemma imgs_mono {S T : Finset ℕ} (h : S ⊆ T) (B : Finset ℕ) : imgs S B ⊆ imgs T B := by
  intro v hv
  obtain ⟨c, hc, b, hb, rfl⟩ := mem_imgs.1 hv
  exact mem_imgs.2 ⟨c, h hc, b, hb, rfl⟩

lemma card_imgs {S B : Finset ℕ} (hS : S ⊆ C11) (hB : ∀ b ∈ B, Nat.Coprime b 6) :
    (imgs S B).card = S.card * B.card := by
  unfold imgs
  rw [Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨c, b⟩ hp ⟨c', b'⟩ hp' h
  have hp1 := Finset.mem_product.1 (Finset.mem_coe.1 hp)
  have hp2 := Finset.mem_product.1 (Finset.mem_coe.1 hp')
  have h' : c * b = c' * b' := h
  have hcc := C11_unique (hS hp1.1) (hS hp2.1) (hB b hp1.2) (hB b' hp2.2) h'
  subst hcc
  have hc0 : 0 < c := C11_pos (hS hp1.1)
  have : b = b' := Nat.eq_of_mul_eq_mul_left hc0 h'
  subst this
  rfl

lemma disj_imgs {S T B : Finset ℕ} (hS : S ⊆ C11) (hT : T ⊆ C11) (hST : Disjoint S T)
    (hB : ∀ b ∈ B, Nat.Coprime b 6) : Disjoint (imgs S B) (imgs T B) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  obtain ⟨c, hc, b, hb, rfl⟩ := mem_imgs.1 hv
  obtain ⟨c', hc', b', hb', he⟩ := mem_imgs.1 hv'
  have hcc := C11_unique (hS hc) (hT hc') (hB b hb) (hB b' hb') he.symm
  subst hcc
  exact Finset.disjoint_left.1 hST hc hc'

lemma disj_base {M : ℕ} {S B : Finset ℕ} (hS : S ⊆ C9) : Disjoint (polBase M B) (imgs S B) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  exact (Finset.mem_filter.1 hv).2 (imgs_mono hS B hv')

lemma C9_half {c : ℕ} (hc : c ∈ C9) : c = 2 * (c / 2) ∧ 1 ≤ c / 2 ∧ c / 2 ≤ 96 := by
  simp only [C9, Finset.mem_insert, Finset.mem_singleton] at hc
  omega

lemma imgs_C9_sub {M : ℕ} {B : Finset ℕ} (hB : Adm M B) :
    imgs C9 B ⊆ (Icc 1 (M - 1)).image (fun j => 2 * j) := by
  intro v hv
  obtain ⟨c, hc, b, hb, rfl⟩ := mem_imgs.1 hv
  have hb0 := hB.pos b hb
  have hbig := hB.big b hb
  obtain ⟨h1, h2, h3⟩ := C9_half hc
  have hp : 0 < (c / 2) * b := Nat.mul_pos (by omega) hb0
  have hle : (c / 2) * b ≤ 96 * b := Nat.mul_le_mul_right b h3
  refine Finset.mem_image.2 ⟨(c / 2) * b, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
  rw [← mul_assoc, ← h1]

/-- `|polBase| + 9 |B| = M - 1`. -/
lemma card_base {M : ℕ} {B : Finset ℕ} (hB : Adm M B) :
    (polBase M B).card + 9 * B.card = M - 1 := by
  have hsub := imgs_C9_sub hB
  have hu : polBase M B ∪ imgs C9 B = (Icc 1 (M - 1)).image (fun j => 2 * j) := by
    ext v
    simp only [polBase, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | h)
      · exact h
      · exact hsub h
    · intro h
      by_cases hv : v ∈ imgs C9 B
      · exact Or.inr hv
      · exact Or.inl ⟨h, hv⟩
  have hd : Disjoint (polBase M B) (imgs C9 B) := disj_base (subset_refl _)
  have hcard := congrArg Finset.card hu
  rw [Finset.card_union_eq_card_add_card.2 hd, card_imgs C9_sub hB.cop] at hcard
  have hC9 : C9.card = 9 := by decide
  rw [hC9] at hcard
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)] at hcard
  simp only [Nat.card_Icc] at hcard
  omega

lemma polBase_even {M : ℕ} {B : Finset ℕ} {v : ℕ} (hv : v ∈ polBase M B) : v % 2 = 0 := by
  obtain ⟨hv1, -⟩ := Finset.mem_filter.1 hv
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv1
  omega

/-- **Cardinality.** `|polU M B| = M - 1 - |B|`. -/
theorem pol_card {M : ℕ} {B : Finset ℕ} (hB : Adm M B) : (polU M B).card = M - 1 - B.card := by
  have hbase := card_base hB
  have hAB : Disjoint (imgs RA B) (imgs RB B) :=
    disj_imgs (by decide) (by decide) disj_RB_RA.symm hB.cop
  have hAC : Disjoint (imgs RA B) (imgs RC B) :=
    disj_imgs (by decide) (by decide) disj_RC_RA.symm hB.cop
  have hBC : Disjoint (imgs RB B) (imgs RC B) :=
    disj_imgs (by decide) (by decide) disj_RC_RB.symm hB.cop
  have hbC : Disjoint (polBase M B) (imgs RC B) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    have hev := polBase_even hv
    obtain ⟨c, hc, b, hb, rfl⟩ := mem_imgs.1 hv'
    have hodd := odd_of_coprime_six (hB.cop b hb)
    simp only [RC, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> omega
  have d1 : Disjoint (polBase M B ∪ imgs RA B) (imgs RB B) :=
    Finset.disjoint_union_left.2 ⟨disj_base RB_sub_C9, hAB⟩
  have d2 : Disjoint (polBase M B ∪ imgs RA B ∪ imgs RB B) (imgs RC B) :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hbC, hAC⟩, hBC⟩
  have d0 : Disjoint (polBase M B) (imgs RA B) := disj_base RA_sub_C9
  unfold polU
  rw [Finset.card_union_eq_card_add_card.2 d2, Finset.card_union_eq_card_add_card.2 d1,
    Finset.card_union_eq_card_add_card.2 d0, card_imgs RA_sub hB.cop, card_imgs RB_sub hB.cop,
    card_imgs RC_sub hB.cop]
  have h1 : RA.card = 4 := by decide
  have h2 : RB.card = 2 := by decide
  have h3 : RC.card = 2 := by decide
  rw [h1, h2, h3]
  omega

/-! ### Exact value and consequences -/

/-- **Exact value of the anchor** (Poliakova; the formalisation is ours). -/
theorem pol_isML {M : ℕ} {B : Finset ℕ} (hB : Adm M B) :
    IsMLS (polU M B) (polSh M B) (1 / (M : ℝ)) :=
  ⟨⟨1 / (2 * (M : ℝ)), fun v hv => pol_wit hB v hv⟩,
    fun _ hδ => not_lonelyS_of_cover (fun t => pol_cover hB t) hδ⟩

lemma pol_pos {M : ℕ} {B : Finset ℕ} (hB : Adm M B) : ∀ v ∈ polU M B, 0 < v := by
  intro v hv
  rcases mem_polU_cases hv with ⟨j, hj1, -, -, rfl⟩ | ⟨c, hc, b, hb, rfl⟩ |
    ⟨c, hc, b, hb, rfl⟩ | ⟨c, hc, b, hb, rfl⟩
  · omega
  · exact Nat.mul_pos (C11_pos (RA_sub hc)) (hB.pos b hb)
  · exact Nat.mul_pos (C11_pos (RB_sub hc)) (hB.pos b hb)
  · exact Nat.mul_pos (C11_pos (RC_sub hc)) (hB.pos b hb)

/-- Poliakova's counterexample to the shifted conjecture for `n ≥ 97` (scale set `B = {1}`;
her bound `n ≥ 95` is not formalised).  Positive integer speeds, real shifts. -/
theorem poliakova_counterexample (n : ℕ) (hn : 97 ≤ n) :
    ∃ (V : Finset ℕ) (s : ℕ → ℝ), V.card = n ∧ (∀ v ∈ V, 0 < v) ∧
      ¬ LonelyS V s (1 / ((n : ℝ) + 1)) := by
  have hB : Adm (n + 2) {1} :=
    ⟨by omega, fun b hb => by rw [Finset.mem_singleton] at hb; omega,
      fun b hb => by rw [Finset.mem_singleton] at hb; subst hb; decide,
      fun b hb => by rw [Finset.mem_singleton] at hb; subst hb; omega⟩
  refine ⟨polU (n + 2) {1}, polSh (n + 2) {1}, ?_, pol_pos hB, ?_⟩
  · rw [pol_card hB, Finset.card_singleton]; omega
  · have h := (pol_isML hB).2 (1 / ((n : ℝ) + 1)) (by
      push_cast
      apply one_div_lt_one_div_of_lt (by positivity)
      linarith)
    exact h

/-- R2 with `0 ≤ η ≤ 1/(8M)`. -/
theorem pol_robust_8 {M : ℕ} {B : Finset ℕ} (hB : Adm M B) {η x : ℝ} (hη : 0 ≤ η)
    (h8 : η ≤ 1 / (8 * (M : ℝ)))
    (h : ∀ v ∈ polU M B, 1 / (M : ℝ) - η ≤ dist1 (x * v + polSh M B v)) :
    ∀ j : ℕ, 1 ≤ j → j ≤ M - 1 → 1 / (M : ℝ) - 2 * η ≤ dist1 ((j : ℝ) * (2 * x)) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (by have := hB.hM; omega)
  have e : 1 / (8 * (M : ℝ)) = (1 / (M : ℝ)) / 8 := by field_simp
  have hp : (0 : ℝ) < 1 / (M : ℝ) := one_div_pos.2 hMpos
  exact pol_robust hB hη (by linarith) h

end ShiftedHardness

import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.LonelyNPRegime

/-!
# Shifted lonely runners and Poliakova's configuration: definitions and bookkeeping

Written and checked with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  A continuous-integration build of this file is pending (see the repository README).

Conventions as in `LonelyNP`: `dist1 x = |x - round x|`.  A shifted instance is a finite set
`V : Finset ℕ` of speeds with a shift function `s : ℕ → ℝ`; it is `δ`-lonely when some real time
`t` has `δ ≤ dist1 (t * v + s v)` for every `v ∈ V`.

Poliakova's configuration (arXiv 2609.23952, Section 3, the rule of her Theorem 7), with `M ≥ 4`,
`δ = 1/M`: base speeds `2j` (`1 ≤ j ≤ M-1`, shift `0`); at every scale `b ∈ B` the speeds
`8b, 32b, 192b` are removed, `12b, 24b, 48b, 96b` get the shift `(1+δ)/2`, `16b, 64b` get `-δ`, and
`3b, 9b` are added with shift `1/4`.  The construction and the case analysis are Poliakova's.

Admissibility `Adm M B`: `M ≥ 4`, every `b ∈ B` positive, coprime to `6`, `96 b + 3 ≤ M`.

Contents: `LonelyS`, `IsMLS`, `lonelyS_zero_iff`, `dist1` helpers, `C9 RA RB RC C11`, `imgs`,
`polBase`, `polU`, `polSh`, `Adm`, the 2-3-adic uniqueness `C11_unique`, membership and shift
evaluation lemmas.  The cardinality `|polU M B| = M - 1 - |B|` is NOT in this file.
-/

open Finset LonelyNP

namespace ShiftedHardness

/-! ### Shifted loneliness -/

/-- `V` with shifts `s` is `δ`-lonely: some time keeps every runner at distance `≥ δ` from `ℤ`. -/
def LonelyS (V : Finset ℕ) (s : ℕ → ℝ) (δ : ℝ) : Prop :=
  ∃ t : ℝ, ∀ v ∈ V, δ ≤ dist1 (t * v + s v)

/-- `m` is the maximal loneliness of the shifted instance `(V, s)`. -/
def IsMLS (V : Finset ℕ) (s : ℕ → ℝ) (m : ℝ) : Prop :=
  LonelyS V s m ∧ ∀ δ : ℝ, m < δ → ¬ LonelyS V s δ

/-- With all shifts zero, shifted loneliness is the loneliness of `LonelyNP`. -/
lemma lonelyS_zero_iff (V : Finset ℕ) (δ : ℝ) : LonelyS V (fun _ => 0) δ ↔ Lonely V δ := by
  simp only [LonelyS, Lonely, add_zero]

lemma LonelyS.mono {V : Finset ℕ} {s : ℕ → ℝ} {δ δ' : ℝ} (h : LonelyS V s δ) (hδ : δ' ≤ δ) :
    LonelyS V s δ' := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun v hv => hδ.trans (ht v hv)⟩

/-- A pointwise cover at level `θ` excludes every level above `θ`. -/
lemma not_lonelyS_of_cover {V : Finset ℕ} {s : ℕ → ℝ} {θ : ℝ}
    (h : ∀ t : ℝ, ∃ v ∈ V, dist1 (t * v + s v) ≤ θ) {δ : ℝ} (hδ : θ < δ) : ¬ LonelyS V s δ := by
  rintro ⟨t, ht⟩
  obtain ⟨v, hv, hd⟩ := h t
  have := ht v hv
  linarith

/-! ### `dist1` helpers -/

lemma dist1_le_sub (x : ℝ) (n : ℤ) : dist1 x ≤ |x - n| := by
  unfold dist1; exact round_le x n

/-- Upper bound for `dist1` from an explicit nearby integer. -/
lemma dist1_le_of (x : ℝ) (n : ℤ) (ε : ℝ) (h1 : -ε ≤ x - n) (h2 : x - n ≤ ε) : dist1 x ≤ ε :=
  (dist1_le_sub x n).trans (abs_le.2 ⟨h1, h2⟩)

lemma dist1_int_add (n : ℤ) (z : ℝ) : dist1 ((n : ℝ) + z) = dist1 z := by
  rw [add_comm]; exact dist1_add_int z n

/-- Lower bound `e/q ≤ dist1 (n/q)` for an integer `n` with `e ≤ n ≤ q - e`, `e ≥ 1`. -/
lemma le_dist1_of_bounds (n : ℤ) (q : ℕ) (hq : 0 < q) (e : ℤ) (he : 1 ≤ e) (h1 : e ≤ n)
    (h2 : n ≤ (q : ℤ) - e) : (e : ℝ) / q ≤ dist1 ((n : ℝ) / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [le_dist1_iff]
  have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast (by omega : (0 : ℤ) ≤ n)
  have hnq : (n : ℝ) < q := by exact_mod_cast (by omega : n < (q : ℤ))
  have hfr : Int.fract ((n : ℝ) / q) = (n : ℝ) / q :=
    Int.fract_eq_self.2 ⟨div_nonneg hn0 hq'.le, (div_lt_one hq').2 hnq⟩
  rw [hfr]
  have h1' : (e : ℝ) ≤ n := by exact_mod_cast h1
  have h2' : (n : ℝ) ≤ q - e := by exact_mod_cast h2
  constructor
  · exact div_le_div_of_nonneg_right h1' hq'.le
  · have e1 : (1 : ℝ) - (e : ℝ) / q = ((q : ℝ) - e) / q := by
      field_simp
    rw [e1]
    exact div_le_div_of_nonneg_right h2' hq'.le

/-- `1/q ≤ dist1 (n/q)` when `q ∤ n`. -/
lemma one_div_le_dist1_of_not_dvd (n : ℤ) (q : ℕ) (hq : 0 < q) (h : ¬ (q : ℤ) ∣ n) :
    1 / (q : ℝ) ≤ dist1 ((n : ℝ) / q) := by
  have key := LonelyNPRegime.dist1_ge_of_int n q hq 1 (fun k => by
    have hne : n - k * q ≠ 0 := fun h0 => h ⟨k, by linear_combination h0⟩
    have := Int.one_le_abs hne
    exact_mod_cast this)
  simpa using key

/-! ### Poliakova's configuration -/

/-- The nine multipliers of the speeds touched by one application of the rule. -/
def C9 : Finset ℕ := {8, 12, 16, 24, 32, 48, 64, 96, 192}
/-- Multipliers rephased to `(1+δ)/2`. -/
def RA : Finset ℕ := {12, 24, 48, 96}
/-- Multipliers rephased to `-δ`. -/
def RB : Finset ℕ := {16, 64}
/-- Multipliers of the added runners (shift `1/4`). -/
def RC : Finset ℕ := {3, 9}
/-- All multipliers that occur. -/
def C11 : Finset ℕ := {3, 8, 9, 12, 16, 24, 32, 48, 64, 96, 192}

lemma RA_sub_C9 : RA ⊆ C9 := by decide
lemma RB_sub_C9 : RB ⊆ C9 := by decide
lemma RA_sub : RA ⊆ C11 := by decide
lemma RB_sub : RB ⊆ C11 := by decide
lemma RC_sub : RC ⊆ C11 := by decide
lemma C9_sub : C9 ⊆ C11 := by decide
lemma disj_RB_RA : Disjoint RB RA := by decide
lemma disj_RC_RA : Disjoint RC RA := by decide
lemma disj_RC_RB : Disjoint RC RB := by decide

/-- `{c * b : c ∈ S, b ∈ B}`. -/
def imgs (S B : Finset ℕ) : Finset ℕ := (S ×ˢ B).image (fun p => p.1 * p.2)

lemma mem_imgs {S B : Finset ℕ} {v : ℕ} : v ∈ imgs S B ↔ ∃ c ∈ S, ∃ b ∈ B, c * b = v := by
  unfold imgs
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨c, b, ⟨hc, hb⟩, h⟩; exact ⟨c, hc, b, hb, h⟩
  · rintro ⟨c, hc, b, hb, h⟩; exact ⟨c, b, ⟨hc, hb⟩, h⟩

/-- Base speeds `2j`, `1 ≤ j ≤ M-1`, that no application touches. -/
def polBase (M : ℕ) (B : Finset ℕ) : Finset ℕ :=
  ((Icc 1 (M - 1)).image (fun j => 2 * j)).filter (fun v => v ∉ imgs C9 B)

/-- The speeds of Poliakova's configuration. -/
def polU (M : ℕ) (B : Finset ℕ) : Finset ℕ :=
  polBase M B ∪ imgs RA B ∪ imgs RB B ∪ imgs RC B

/-- The shifts of Poliakova's configuration (`δ = 1/M`). -/
noncomputable def polSh (M : ℕ) (B : Finset ℕ) (v : ℕ) : ℝ :=
  if v ∈ imgs RA B then (1 + 1 / (M : ℝ)) / 2
  else if v ∈ imgs RB B then -(1 / (M : ℝ))
  else if v ∈ imgs RC B then 1 / 4 else 0

/-- Admissibility. -/
structure Adm (M : ℕ) (B : Finset ℕ) : Prop where
  hM : 4 ≤ M
  pos : ∀ b ∈ B, 0 < b
  cop : ∀ b ∈ B, Nat.Coprime b 6
  big : ∀ b ∈ B, 96 * b + 3 ≤ M

/-! ### 2-3-adic uniqueness -/

lemma dvd_six_pow {c : ℕ} (hc : c ∈ C11) : c ∣ 6 ^ 7 := by
  simp only [C11, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma coprime_of_mem_C11 {c b : ℕ} (hc : c ∈ C11) (hb : Nat.Coprime b 6) : Nat.Coprime c b :=
  Nat.Coprime.coprime_dvd_left (dvd_six_pow hc) (Nat.Coprime.pow_left 7 (Nat.Coprime.symm hb))

/-- `c b = c' b'` with `c, c' ∈ C11` and `b, b'` coprime to `6` forces `c = c'`. -/
lemma C11_unique {c c' b b' : ℕ} (hc : c ∈ C11) (hc' : c' ∈ C11) (hb : Nat.Coprime b 6)
    (hb' : Nat.Coprime b' 6) (h : c * b = c' * b') : c = c' := by
  have h1 : c ∣ c' * b' := ⟨b, h.symm⟩
  have h2 : c' ∣ c * b := ⟨b', h⟩
  exact Nat.dvd_antisymm ((coprime_of_mem_C11 hc hb').dvd_of_dvd_mul_right h1)
    ((coprime_of_mem_C11 hc' hb).dvd_of_dvd_mul_right h2)

lemma odd_of_coprime_six {b : ℕ} (hb : Nat.Coprime b 6) : b % 2 = 1 := by
  by_contra h
  have h2 : 2 ∣ Nat.gcd b 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) (by norm_num)
  rw [Nat.Coprime.gcd_eq_one hb] at h2
  omega

/-! ### Membership and shifts -/

lemma mem_polU_RA {M : ℕ} {B : Finset ℕ} {c b : ℕ} (hc : c ∈ RA) (hb : b ∈ B) :
    c * b ∈ polU M B := by
  simp only [polU, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inr (mem_imgs.2 ⟨c, hc, b, hb, rfl⟩)))

lemma mem_polU_RB {M : ℕ} {B : Finset ℕ} {c b : ℕ} (hc : c ∈ RB) (hb : b ∈ B) :
    c * b ∈ polU M B := by
  simp only [polU, Finset.mem_union]
  exact Or.inl (Or.inr (mem_imgs.2 ⟨c, hc, b, hb, rfl⟩))

lemma mem_polU_RC {M : ℕ} {B : Finset ℕ} {c b : ℕ} (hc : c ∈ RC) (hb : b ∈ B) :
    c * b ∈ polU M B := by
  simp only [polU, Finset.mem_union]
  exact Or.inr (mem_imgs.2 ⟨c, hc, b, hb, rfl⟩)

lemma mem_polU_base {M : ℕ} {B : Finset ℕ} {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ M - 1)
    (hn : 2 * j ∉ imgs C9 B) : 2 * j ∈ polU M B := by
  simp only [polU, Finset.mem_union]
  refine Or.inl (Or.inl (Or.inl ?_))
  exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨h1, h2⟩, rfl⟩, hn⟩

lemma polSh_RA {M : ℕ} {B : Finset ℕ} {c b : ℕ} (hc : c ∈ RA) (hb : b ∈ B) :
    polSh M B (c * b) = (1 + 1 / (M : ℝ)) / 2 := by
  unfold polSh
  rw [if_pos (mem_imgs.2 ⟨c, hc, b, hb, rfl⟩)]

lemma polSh_RB {M : ℕ} {B : Finset ℕ} (hB : Adm M B) {c b : ℕ} (hc : c ∈ RB) (hb : b ∈ B) :
    polSh M B (c * b) = -(1 / (M : ℝ)) := by
  have hnA : c * b ∉ imgs RA B := by
    intro h
    obtain ⟨c', hc', b', hb', he⟩ := mem_imgs.1 h
    have hcc := C11_unique (RB_sub hc) (RA_sub hc') (hB.cop b hb) (hB.cop b' hb') he.symm
    subst hcc
    exact Finset.disjoint_left.1 disj_RB_RA hc hc'
  unfold polSh
  rw [if_neg hnA, if_pos (mem_imgs.2 ⟨c, hc, b, hb, rfl⟩)]

lemma polSh_RC {M : ℕ} {B : Finset ℕ} (hB : Adm M B) {c b : ℕ} (hc : c ∈ RC) (hb : b ∈ B) :
    polSh M B (c * b) = 1 / 4 := by
  have hnA : c * b ∉ imgs RA B := by
    intro h
    obtain ⟨c', hc', b', hb', he⟩ := mem_imgs.1 h
    have hcc := C11_unique (RC_sub hc) (RA_sub hc') (hB.cop b hb) (hB.cop b' hb') he.symm
    subst hcc
    exact Finset.disjoint_left.1 disj_RC_RA hc hc'
  have hnB : c * b ∉ imgs RB B := by
    intro h
    obtain ⟨c', hc', b', hb', he⟩ := mem_imgs.1 h
    have hcc := C11_unique (RC_sub hc) (RB_sub hc') (hB.cop b hb) (hB.cop b' hb') he.symm
    subst hcc
    exact Finset.disjoint_left.1 disj_RC_RB hc hc'
  unfold polSh
  rw [if_neg hnA, if_neg hnB, if_pos (mem_imgs.2 ⟨c, hc, b, hb, rfl⟩)]

/-- An untouched even speed has shift `0`. -/
lemma polSh_base {M : ℕ} {B : Finset ℕ} (hB : Adm M B) {j : ℕ} (hn : 2 * j ∉ imgs C9 B) :
    polSh M B (2 * j) = 0 := by
  have hnA : 2 * j ∉ imgs RA B := by
    intro h
    obtain ⟨c, hc, b, hb, he⟩ := mem_imgs.1 h
    exact hn (mem_imgs.2 ⟨c, RA_sub_C9 hc, b, hb, he⟩)
  have hnB : 2 * j ∉ imgs RB B := by
    intro h
    obtain ⟨c, hc, b, hb, he⟩ := mem_imgs.1 h
    exact hn (mem_imgs.2 ⟨c, RB_sub_C9 hc, b, hb, he⟩)
  have hnC : 2 * j ∉ imgs RC B := by
    intro h
    obtain ⟨c, hc, b, hb, he⟩ := mem_imgs.1 h
    have hodd := odd_of_coprime_six (hB.cop b hb)
    simp only [RC, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> omega
  unfold polSh
  rw [if_neg hnA, if_neg hnB, if_neg hnC]

/-- Every speed of the configuration is an untouched base speed or `c b` with `c ∈ RA ∪ RB ∪ RC`. -/
lemma mem_polU_cases {M : ℕ} {B : Finset ℕ} {v : ℕ} (hv : v ∈ polU M B) :
    (∃ j : ℕ, 1 ≤ j ∧ j ≤ M - 1 ∧ 2 * j ∉ imgs C9 B ∧ v = 2 * j) ∨
    (∃ c ∈ RA, ∃ b ∈ B, c * b = v) ∨ (∃ c ∈ RB, ∃ b ∈ B, c * b = v) ∨
    (∃ c ∈ RC, ∃ b ∈ B, c * b = v) := by
  simp only [polU, Finset.mem_union] at hv
  rcases hv with ((hv | hv) | hv) | hv
  · left
    obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv1
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
    exact ⟨j, hj1, hj2, hv2, rfl⟩
  · exact Or.inr (Or.inl (mem_imgs.1 hv))
  · exact Or.inr (Or.inr (Or.inl (mem_imgs.1 hv)))
  · exact Or.inr (Or.inr (Or.inr (mem_imgs.1 hv)))

end ShiftedHardness

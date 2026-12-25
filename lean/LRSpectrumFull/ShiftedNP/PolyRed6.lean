import Mathlib
import LRSpectrumFull.ShiftedNP.PolyRed5
import LRSpectrumFull.ShiftedNP.Bridge

/-!
# Link 2b: list versions of Poliakova's configuration and the shift invariance

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  CI build pending.

Computable (list) versions `polUL`, `aSh` of the anchor `polU M (bSet G)` and of its shifts `polSh`
(shift `(M+1)/(2M)`, `(M-1)/M ≡ -1/M`, `1/4`, `0` chosen by the same if-chain on membership tests),
with the facts `mem_polUL` and `aSh_spec`; and the invariance lemma `shlonely1_congr`: membership in
`SHLONELY1` depends only on the speed set and on the shifts modulo `ℤ`.
-/

open Finset LonelyNP LonelyNPRegime ShiftedHardness LonelyCx

namespace ShiftedNP

def RAl : List ℕ := [12, 24, 48, 96]
def RBl : List ℕ := [16, 64]
def RCl : List ℕ := [3, 9]
def C9l : List ℕ := [8, 12, 16, 24, 32, 48, 64, 96, 192]

/-- The scale list `6 i + 1`, `i < G`. -/
def Bl (G : ℕ) : List ℕ := (List.range G).map fun i => 6 * i + 1

lemma Bl_toFinset (G : ℕ) : (Bl G).toFinset = bSet G := by
  unfold Bl bSet; ext x; simp

lemma RAl_toFinset : RAl.toFinset = RA := by decide
lemma RBl_toFinset : RBl.toFinset = RB := by decide
lemma RCl_toFinset : RCl.toFinset = RC := by decide
lemma C9l_toFinset : C9l.toFinset = C9 := by decide

def imgsL (S B : List ℕ) : List ℕ := S.flatMap fun c => B.map fun b => c * b

lemma mem_imgsL {S B : List ℕ} {v : ℕ} : v ∈ imgsL S B ↔ v ∈ imgs S.toFinset B.toFinset := by
  rw [mem_imgs]
  unfold imgsL
  simp only [List.mem_flatMap, List.mem_map, List.mem_toFinset]

/-- The untouched base speeds `2 j`, `1 ≤ j ≤ M - 1`. -/
def polBaseL (M G : ℕ) : List ℕ :=
  ((List.range (M - 1)).map fun j => 2 * (j + 1)).filter fun v => !decide (v ∈ imgsL C9l (Bl G))

def polUL (M G : ℕ) : List ℕ :=
  polBaseL M G ++ imgsL RAl (Bl G) ++ imgsL RBl (Bl G) ++ imgsL RCl (Bl G)

lemma mem_polUL {M G v : ℕ} : v ∈ polUL M G ↔ v ∈ polU M (bSet G) := by
  have hA : v ∈ imgsL RAl (Bl G) ↔ v ∈ imgs RA (bSet G) := by
    rw [mem_imgsL, RAl_toFinset, Bl_toFinset]
  have hB : v ∈ imgsL RBl (Bl G) ↔ v ∈ imgs RB (bSet G) := by
    rw [mem_imgsL, RBl_toFinset, Bl_toFinset]
  have hC : v ∈ imgsL RCl (Bl G) ↔ v ∈ imgs RC (bSet G) := by
    rw [mem_imgsL, RCl_toFinset, Bl_toFinset]
  have h9 : v ∈ imgsL C9l (Bl G) ↔ v ∈ imgs C9 (bSet G) := by
    rw [mem_imgsL, C9l_toFinset, Bl_toFinset]
  have hbase : v ∈ polBaseL M G ↔ v ∈ polBase M (bSet G) := by
    unfold polBaseL polBase
    simp only [List.mem_filter, List.mem_map, List.mem_range, Finset.mem_filter, Finset.mem_image,
      Finset.mem_Icc, Bool.not_eq_true', decide_eq_false_iff_not, h9]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hn⟩
      exact ⟨⟨j + 1, ⟨by omega, by omega⟩, rfl⟩, hn⟩
    · rintro ⟨⟨j, ⟨h1, h2⟩, rfl⟩, hn⟩
      exact ⟨⟨j - 1, by omega, by congr 1; omega⟩, hn⟩
  unfold polUL polU
  simp only [List.mem_append, Finset.mem_union, hbase, hA, hB, hC]

/-- The shift `(a, b)` (numerator, denominator) of an anchor speed `u`, by the same if-chain as `polSh`. -/
def aSh (M G u : ℕ) : ℕ × ℕ :=
  if u ∈ imgsL RAl (Bl G) then (M + 1, 2 * M)
  else if u ∈ imgsL RBl (Bl G) then (M - 1, M)
  else if u ∈ imgsL RCl (Bl G) then (1, 4) else (0, 1)

lemma aSh_den_pos (M G u : ℕ) (hM : 4 ≤ M) : 0 < (aSh M G u).2 := by
  unfold aSh; split_ifs <;> simp <;> omega

lemma aSh_lt (M G u : ℕ) (hM : 4 ≤ M) : (aSh M G u).1 < (aSh M G u).2 ∧ (aSh M G u).2 ≤ 2 * M := by
  unfold aSh; split_ifs <;> simp <;> omega

/-- `polSh` is the rational `a/b` modulo `ℤ`. -/
lemma aSh_spec (M G u : ℕ) (hM : 4 ≤ M) :
    ∃ n : ℤ, polSh M (bSet G) u = ((aSh M G u).1 : ℝ) / ((aSh M G u).2 : ℝ) + n := by
  have hMr : (M : ℝ) ≠ 0 := by have : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
                               exact this.ne'
  have hA : u ∈ imgsL RAl (Bl G) ↔ u ∈ imgs RA (bSet G) := by
    rw [mem_imgsL, RAl_toFinset, Bl_toFinset]
  have hB : u ∈ imgsL RBl (Bl G) ↔ u ∈ imgs RB (bSet G) := by
    rw [mem_imgsL, RBl_toFinset, Bl_toFinset]
  have hC : u ∈ imgsL RCl (Bl G) ↔ u ∈ imgs RC (bSet G) := by
    rw [mem_imgsL, RCl_toFinset, Bl_toFinset]
  unfold aSh polSh
  simp only [hA, hB, hC]
  split_ifs
  · refine ⟨0, ?_⟩
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Int.cast_zero, add_zero]
    push_cast
    field_simp
  · refine ⟨-1, ?_⟩
    have h1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    simp only [h1]
    push_cast
    field_simp
    ring
  · refine ⟨0, ?_⟩
    norm_num
  · refine ⟨0, ?_⟩
    norm_num

/-! ### invariance of `SHLONELY1` -/

lemma dist1_add_int' (x : ℝ) (n : ℤ) : dist1 (x + n) = dist1 x := LonelyNP.dist1_add_int x n

/-- Membership in `SHLONELY1` depends only on the speeds and on the shifts modulo `ℤ`. -/
theorem shlonely1_congr {l1 l2 : List Run} (hw1 : WFR l1) (hw2 : WFR l2)
    (hlen : l1.length = l2.length)
    (h12 : ∀ x ∈ l1, ∃ y ∈ l2, y.1 = x.1 ∧ ∃ n : ℤ, shiftOf x = shiftOf y + n)
    (h21 : ∀ y ∈ l2, ∃ x ∈ l1, x.1 = y.1 ∧ ∃ n : ℤ, shiftOf y = shiftOf x + n) :
    l1 ∈ SHLONELY1 ↔ l2 ∈ SHLONELY1 := by
  have key : ∀ (a b : List Run) (δ : ℝ),
      (∀ x ∈ a, ∃ y ∈ b, y.1 = x.1 ∧ ∃ n : ℤ, shiftOf x = shiftOf y + n) →
      SLonely b δ → SLonely a δ := by
    intro a b δ hab ⟨t, ht⟩
    refine ⟨t, fun x hx => ?_⟩
    obtain ⟨y, hy, h1, n, hn⟩ := hab x hx
    have := ht y hy
    rw [h1] at this
    rw [hn]
    have e : t * (x.1 : ℝ) + (shiftOf y + n) = (t * x.1 + shiftOf y) + n := by ring
    rw [e, dist1_add_int']
    exact this
  have h21' : ∀ y ∈ l2, ∃ x ∈ l1, x.1 = y.1 ∧ ∃ n : ℤ, shiftOf y = shiftOf x + n := h21
  have hrev : ∀ y ∈ l2, ∃ x ∈ l1, x.1 = y.1 ∧ ∃ n : ℤ, shiftOf y = shiftOf x + n := h21'
  have key2 : ∀ (δ : ℝ), SLonely l1 δ → SLonely l2 δ := by
    intro δ ⟨t, ht⟩
    refine ⟨t, fun y hy => ?_⟩
    obtain ⟨x, hx, h1, n, hn⟩ := hrev y hy
    have := ht x hx
    rw [h1] at this
    rw [hn]
    have e : t * (y.1 : ℝ) + (shiftOf x + n) = (t * y.1 + shiftOf x) + n := by ring
    rw [e, dist1_add_int']
    exact this
  unfold SHLONELY1 SHLONELY
  simp only [Set.mem_setOf_eq]
  rw [hlen]
  constructor
  · rintro ⟨-, h2, h3⟩; exact ⟨hw2, h2, key2 _ h3⟩
  · rintro ⟨-, h2, h3⟩; exact ⟨hw1, h2, key _ _ _ h12 h3⟩

end ShiftedNP

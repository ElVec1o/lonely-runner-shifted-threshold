import Mathlib
import LRSpectrumFull.CxGap5d
import LRSpectrumFull.ShiftedNP.PolyRed4

/-!
# Link 2a: compressing the variable names

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  CI build pending.

`PolyRed3.bound` (the sum of the variable names) is exponential in the input size when variable names are
written in binary.  Here the variables occurring in a formula are renamed to their rank `0 .. k-1`
(`renk` over the duplicate-free variable list `vsOf`).  Results (set-level, pure data):

* `satL_prepF : SatL φ ↔ SatL (prepF φ)` (for every list formula);
* `shapeOK_prepF`, and `wf_prepF : ShapeOK φ → LonelyCxGap.WF (prepC φ) (prepF φ)`,
  with `8 ≤ prepC φ`, so that the formula is in the domain of the archive's computable gap-construction
  infrastructure (`CxGap5b`: `Dof`, `qL_eq`, `rrL_eq`, ...).
-/

namespace ShiftedNP

open LonelyCx

/-- The duplicate-free list of variables occurring in `φ`. -/
def vsOf (φ : List (List Lit)) : List ℕ := dedupL (φ.flatten.map Prod.fst)

/-- The rank of `v` among the variables `vs`. -/
def renk (vs : List ℕ) (v : ℕ) : ℕ := (vs.filter fun x => decide (x < v)).length

/-- The formula with variables renamed to their ranks. -/
def prepF (φ : List (List Lit)) : List (List Lit) :=
  φ.map fun cl => cl.map fun l => (renk (vsOf φ) l.1, l.2)

/-- The number of variables of the padded formula. -/
def prepC (φ : List (List Lit)) : ℕ := max 8 (max φ.length (vsOf φ).length)

lemma mem_vsOf {φ : List (List Lit)} {v : ℕ} : v ∈ vsOf φ ↔ ∃ cl ∈ φ, ∃ l ∈ cl, l.1 = v := by
  unfold vsOf
  rw [dedupL_mem]
  simp only [List.mem_map, List.mem_flatten]
  constructor
  · rintro ⟨l, ⟨cl, hcl, hl⟩, rfl⟩
    exact ⟨cl, hcl, l, hl, rfl⟩
  · rintro ⟨cl, hcl, l, hl, rfl⟩
    exact ⟨l, ⟨cl, hcl, hl⟩, rfl⟩

lemma vsOf_nodup (φ : List (List Lit)) : (vsOf φ).Nodup := dedupL_nodup _

lemma renk_eq_card {vs : List ℕ} (hn : vs.Nodup) (v : ℕ) :
    renk vs v = (vs.toFinset.filter (· < v)).card := by
  unfold renk
  rw [← List.toFinset_card_of_nodup (hn.filter _)]
  congr 1
  ext x
  simp

lemma renk_lt {vs : List ℕ} (hn : vs.Nodup) {v : ℕ} (hv : v ∈ vs) : renk vs v < vs.length := by
  rw [renk_eq_card hn, ← List.toFinset_card_of_nodup hn]
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
  have := h (List.mem_toFinset.2 hv)
  simp at this

lemma renk_strict {vs : List ℕ} (hn : vs.Nodup) {v w : ℕ} (hv : v ∈ vs) (hvw : v < w) :
    renk vs v < renk vs w := by
  rw [renk_eq_card hn, renk_eq_card hn]
  apply Finset.card_lt_card
  refine ⟨fun x hx => ?_, fun h => ?_⟩
  · simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, lt_trans hx.2 hvw⟩
  · have := h (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hv, hvw⟩)
    simp at this

lemma renk_inj {vs : List ℕ} (hn : vs.Nodup) {v w : ℕ} (hv : v ∈ vs) (hw : w ∈ vs)
    (h : renk vs v = renk vs w) : v = w := by
  rcases lt_trichotomy v w with hlt | heq | hgt
  · have := renk_strict hn hv hlt; omega
  · exact heq
  · have := renk_strict hn hw hgt; omega

lemma mem_lit_vsOf {φ : List (List Lit)} {cl : List Lit} (hcl : cl ∈ φ) {l : Lit} (hl : l ∈ cl) :
    l.1 ∈ vsOf φ := mem_vsOf.2 ⟨cl, hcl, l, hl, rfl⟩

lemma satL_prepF (φ : List (List Lit)) : SatL φ ↔ SatL (prepF φ) := by
  classical
  have hn := vsOf_nodup φ
  constructor
  · rintro ⟨ν, hν⟩
    refine ⟨fun k => if h : ∃ v ∈ vsOf φ, renk (vsOf φ) v = k then ν (Classical.choose h) else false,
      fun cl' hcl' => ?_⟩
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hcl'
    obtain ⟨l, hl, hνl⟩ := hν cl hcl
    refine ⟨(renk (vsOf φ) l.1, l.2), List.mem_map.2 ⟨l, hl, rfl⟩, ?_⟩
    have hex : ∃ v ∈ vsOf φ, renk (vsOf φ) v = renk (vsOf φ) l.1 := ⟨l.1, mem_lit_vsOf hcl hl, rfl⟩
    simp only [dif_pos hex]
    obtain ⟨hc1, hc2⟩ := Classical.choose_spec hex
    have := renk_inj hn hc1 (mem_lit_vsOf hcl hl) hc2
    rw [this]; exact hνl
  · rintro ⟨ν', hν'⟩
    refine ⟨fun v => ν' (renk (vsOf φ) v), fun cl hcl => ?_⟩
    obtain ⟨l', hl', hl'ν⟩ := hν' _ (List.mem_map.2 ⟨cl, hcl, rfl⟩)
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
    exact ⟨l, hl, hl'ν⟩

lemma shapeOK_prepF {φ : List (List Lit)} (h : ShapeOK φ) : ShapeOK (prepF φ) := by
  have hn := vsOf_nodup φ
  intro cl' hcl'
  obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hcl'
  obtain ⟨h1, h2, h3⟩ := h cl hcl
  refine ⟨by simpa using h1, by simpa using h2, ?_⟩
  have : (cl.map fun l : Lit => (renk (vsOf φ) l.1, l.2)).map Prod.fst =
      (cl.map Prod.fst).map (renk (vsOf φ)) := by simp [List.map_map, Function.comp_def]
  rw [this]
  refine h3.map_on ?_
  intro x hx y hy hxy
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hy
  exact renk_inj hn (mem_lit_vsOf hcl hl) (mem_lit_vsOf hcl hl') hxy

lemma prepC_ge (φ : List (List Lit)) : 8 ≤ prepC φ := le_max_left _ _

theorem wf_prepF {φ : List (List Lit)} (h : ShapeOK φ) :
    LonelyCxGap.WF (prepC φ) (prepF φ) := by
  have hn := vsOf_nodup φ
  refine ⟨?_, fun cl' hcl' => ?_⟩
  · unfold prepF prepC
    simp only [List.length_map]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  · obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hcl'
    obtain ⟨h1, h2, h3⟩ := h cl hcl
    have hs := shapeOK_prepF h _ hcl'
    refine ⟨?_, hs.2.1, hs.2.2, ?_⟩
    · intro hnil
      have h0 := congrArg List.length hnil
      rw [List.length_map] at h0
      simp only [List.length_nil] at h0
      omega
    · intro l hl
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
      have := renk_lt hn (mem_lit_vsOf hcl hl0)
      unfold prepC
      exact lt_of_lt_of_le this (le_trans (le_max_right _ _) (le_max_right _ _))

end ShiftedNP

open ShiftedNP in
#print axioms wf_prepF
open ShiftedNP in
#print axioms satL_prepF

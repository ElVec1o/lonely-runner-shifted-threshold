import Mathlib
import LRSpectrumFull.ShiftedNP.PolyRed14

/-!
# Link 3d: the reduction `red`, `PTime red`, and `PolyRed SAT3N SHLONELY1`

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  CI build pending.

`red φ = if okB φ then redF (prepC φ) (prepF φ) else [(0, 0, 1)]` where `okB` is the Boolean shape test
(`okB_iff : okB φ = true ↔ ShapeOK φ`).  The three inputs of `redF` are `PTime` (`PTime.dedupL`,
`PTime.list_filter`, ... : `ptime_prepC`, `ptime_prepF`), `ptime_redF` (PolyRed14) gives `PTime red`, and
`red_iff : φ ∈ SAT3N ↔ red φ ∈ SHLONELY1` (PolyRed5, PolyRed11).  Result: `polyRed_sat3N_shlonely1`.
-/

open Finset LonelyNP LonelyNPRegime ShiftedHardness LonelyCx
open LonelyCxGap hiding Lit Form SatL

namespace ShiftedNP

theorem ptime_vsOf : PTime vsOf :=
  (PTime.dedupL.comp' ((PTime.list_map1 PTime.fst').comp' PTime.list_flatten)).of_eq fun φ => rfl

theorem ptime_renk : PTime fun p : List ℕ × ℕ => renk p.1 p.2 := by
  have hc : PTime fun z : ℕ × ℕ => decide (z.2 < z.1) :=
    ((PTime.snd'.add' (PTime.const' 1)).ble' PTime.fst').of_eq fun z => rfl
  exact (PTime.list_length.comp' ((PTime.list_filter hc).comp' (PTime.snd'.pair' PTime.fst'))).of_eq
    fun p => rfl

theorem ptime_prepC : PTime prepC :=
  (ptime_max (PTime.const' 8) (ptime_max PTime.list_length (PTime.list_length.comp' ptime_vsOf))).of_eq
    fun φ => rfl

theorem pb_prepC : PolyBdd psize prepC := by
  have h1 : PolyBdd psize fun φ : List (List Lit) => φ.length := pb_len
  have h2 : PolyBdd psize fun φ : List (List Lit) => (vsOf φ).length := pb_len_of ptime_vsOf
  refine PolyBdd.of_le (fun φ => ?_) ((PolyBdd.const 8).add (h1.add h2))
  show prepC φ ≤ 8 + (φ.length + (vsOf φ).length)
  unfold prepC
  simp only [max_def]
  split_ifs <;> omega

theorem ptime_prepF : PTime prepF := by
  have hin : PTime fun z : (List (List Lit) × List Lit) × Lit => (renk (vsOf z.1.1) z.2.1, z.2.2) :=
    ((ptime_renk.comp' ((ptime_vsOf.comp' (PTime.fst'.comp' PTime.fst')).pair'
      (PTime.fst'.comp' PTime.snd'))).pair' (PTime.snd'.comp' PTime.snd'))
  have hout : PTime fun y : List (List Lit) × List Lit => y.2.map fun l => (renk (vsOf y.1) l.1, l.2) :=
    (PTime.map' (f := fun z : (List (List Lit) × List Lit) × Lit => (renk (vsOf z.1.1) z.2.1, z.2.2))
      (l := fun y => y.2) hin PTime.snd').of_eq fun y => rfl
  exact (PTime.map' (f := fun y : List (List Lit) × List Lit =>
    y.2.map fun l => (renk (vsOf y.1) l.1, l.2)) (l := fun φ => φ) hout PTime.id').of_eq fun φ => rfl

/-! ### the shape test -/

lemma nodup_iff_dedupL (l : List ℕ) : l.Nodup ↔ (dedupL l).length = l.length := by
  have h1 : (dedupL l).length = l.toFinset.card := by
    rw [← dedupL_toFinset, List.toFinset_card_of_nodup (dedupL_nodup l)]
  rw [h1, List.card_toFinset]
  constructor
  · intro h; rw [List.dedup_eq_self.2 h]
  · intro h
    exact List.dedup_eq_self.1 ((List.dedup_sublist l).eq_of_length h)

def okB (φ : List (List Lit)) : Bool :=
  φ.all fun cl => decide (2 ≤ cl.length) && decide (cl.length ≤ 3) &&
    decide ((dedupL (cl.map Prod.fst)).length = cl.length)

lemma okB_iff {φ : List (List Lit)} : okB φ = true ↔ ShapeOK φ := by
  unfold okB ShapeOK
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine forall₂_congr fun cl _ => ?_
  have hn : (cl.map Prod.fst).Nodup ↔ (dedupL (cl.map Prod.fst)).length = cl.length := by
    rw [nodup_iff_dedupL]; simp
  rw [and_assoc, hn]

theorem ptime_okB : PTime okB := by
  have hc : PTime fun z : List (List Lit) × List Lit =>
      decide (2 ≤ z.2.length) && decide (z.2.length ≤ 3) &&
        decide ((dedupL (z.2.map Prod.fst)).length = z.2.length) :=
    ((((PTime.const' 2).ble' (PTime.list_length.comp' PTime.snd')).and'
      ((PTime.list_length.comp' PTime.snd').ble' (PTime.const' 3))).and'
      ((PTime.list_length.comp' (PTime.dedupL.comp' ((PTime.list_map1 PTime.fst').comp' PTime.snd'))).beq'
        (PTime.list_length.comp' PTime.snd')))
  exact (PTime.all' hc (l := fun φ => φ) PTime.id').of_eq fun φ => rfl

/-! ### the reduction -/

def badInst : List Run := [(0, 0, 1)]

def red (φ : List (List Lit)) : List Run :=
  if okB φ = true then redF (prepC φ) (prepF φ) else badInst

theorem ptime_red : PTime red :=
  (PTime.ite' ptime_okB (ptime_redF ptime_prepC pb_prepC ptime_prepF) (PTime.const' badInst)).of_eq
    fun φ => rfl

lemma badInst_not_mem : badInst ∉ SHLONELY1 := by
  rintro ⟨⟨-, h2⟩, -, -⟩
  have := (h2 (0, 0, 1) (by simp [badInst])).1
  exact absurd this (lt_irrefl 0)

theorem red_iff (φ : List (List Lit)) : φ ∈ SAT3N ↔ red φ ∈ SHLONELY1 := by
  by_cases h : ShapeOK φ
  · have hok : okB φ = true := okB_iff.2 h
    have hr : red φ = redF (prepC φ) (prepF φ) := by unfold red; rw [if_pos hok]
    rw [hr, sat3N_iff]
    have hw2 : ∀ cl ∈ prepF φ, 2 ≤ cl.length := fun cl hcl => (shapeOK_prepF h cl hcl).1
    rw [redF_correct (prepC_ge φ) (wf_prepF h) hw2, ← satL_prepF]
    exact ⟨fun hh => hh.2, fun hh => ⟨h, hh⟩⟩
  · have hok : ¬ okB φ = true := fun hh => h (okB_iff.1 hh)
    have hr : red φ = badInst := by unfold red; rw [if_neg hok]
    rw [hr, sat3N_iff]
    exact ⟨fun hh => absurd hh.1 h, fun hh => absurd hh badInst_not_mem⟩

/-- **`PolyRed SAT3N SHLONELY1`**: a polynomial-time many-one reduction (in the archive's `PTime` sense)
from normalised 3-SAT to the shifted Lonely Runner problem at threshold `1/(n+1)`. -/
theorem polyRed_sat3N_shlonely1 : PolyRed SAT3N SHLONELY1 := ⟨red, ptime_red, red_iff⟩

/-- Composition with `PolyRed SAT3 SAT3N` (PolyRed2): `PolyRed SAT3 SHLONELY1`. -/
theorem polyRed_sat3_shlonely1 : PolyRed SAT3 SHLONELY1 :=
  PolyRed.trans sat3_polyRed_sat3N polyRed_sat3N_shlonely1

end ShiftedNP

open ShiftedNP in
#print axioms polyRed_sat3N_shlonely1
open ShiftedNP in
#print axioms polyRed_sat3_shlonely1

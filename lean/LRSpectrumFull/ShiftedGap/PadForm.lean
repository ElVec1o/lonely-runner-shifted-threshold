/-
# Normalisation, step 1: from clauses of 2 or 3 literals to clauses of EXACTLY 3 literals.   STATUS: written, NOT compiled.

Seat LEAN_FIX1, 2026-12-27 (task 4).  Input: `Φ : Finset (Clause ν)` whose clauses have 2 or 3 literals on distinct
variables (this is the shape produced by `ShiftedNP.sat3_polyRed_sat3N`, `ShapeOK`).  Output: `padForm Φ : Finset (Clause (ν+1))`
whose clauses have EXACTLY 3 literals on distinct variables.  One fresh variable `y = Fin.last ν` is shared:

    (l1 or l2)   ~>   (l1 or l2 or y) and (l1 or l2 or not y);       3-literal clauses are only lifted.

* `sat_padForm`      `Sat (padForm Φ) <-> Sat Φ`   (no hypothesis needed).
* `padForm_card3`    every clause of `padForm Φ` has exactly three literals (given `2 or 3` on `Φ`).
* `padForm_dist`     distinct variables inside every clause (given the same on `Φ`).
* `padForm_card_le`  `|padForm Φ| <= 2 |Φ|`.
No repeated clause: `Finset` (and `biUnion` deduplicates).
-/
import Mathlib
import LRSpectrumFull.LonelyNPRegime

open Finset LonelyNPRegime

namespace ShiftedGap

variable {ν : ℕ}

/-- Lift a clause to one more variable. -/
def liftCl (cl : Clause ν) : Clause (ν + 1) := cl.image (fun l => (Fin.castSucc l.1, l.2))

lemma mem_liftCl {cl : Clause ν} {l : Fin (ν + 1) × Bool} :
    l ∈ liftCl cl ↔ ∃ i b, (i, b) ∈ cl ∧ l = (Fin.castSucc i, b) := by
  unfold liftCl
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨i, b⟩, h, rfl⟩
    exact ⟨i, b, h, rfl⟩
  · rintro ⟨i, b, h, rfl⟩
    exact ⟨(i, b), h, rfl⟩

lemma liftCl_inj :
    Function.Injective (fun l : Fin ν × Bool => ((Fin.castSucc l.1 : Fin (ν + 1)), l.2)) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h1 : Fin.castSucc i = Fin.castSucc j := congrArg Prod.fst h
  have h2 : b = c := congrArg Prod.snd h
  rw [Fin.castSucc_inj.1 h1, h2]

lemma card_liftCl (cl : Clause ν) : (liftCl cl).card = cl.card :=
  Finset.card_image_of_injective _ liftCl_inj

lemma lift_fst_ne_last {cl : Clause ν} {l : Fin (ν + 1) × Bool} (h : l ∈ liftCl cl) :
    l.1 ≠ Fin.last ν := by
  obtain ⟨i, b, _, rfl⟩ := mem_liftCl.1 h
  exact (Fin.castSucc_lt_last i).ne

lemma last_not_mem_lift (cl : Clause ν) (s : Bool) : ((Fin.last ν), s) ∉ liftCl cl :=
  fun h => lift_fst_ne_last h rfl

lemma lift_dist {cl : Clause ν} (hd : ∀ l ∈ cl, ∀ l' ∈ cl, l.1 = l'.1 → l = l') :
    ∀ l ∈ liftCl cl, ∀ l' ∈ liftCl cl, l.1 = l'.1 → l = l' := by
  intro l hl l' hl' h
  obtain ⟨i, b, hm, rfl⟩ := mem_liftCl.1 hl
  obtain ⟨j, c, hm', rfl⟩ := mem_liftCl.1 hl'
  have h1 : i = j := Fin.castSucc_inj.1 h
  subst h1
  have h2 : (i, b) = (i, c) := hd _ hm _ hm' rfl
  have hbc : b = c := congrArg Prod.snd h2
  rw [hbc]

/-- The clauses produced from one clause. -/
def padCl (cl : Clause ν) : Finset (Clause (ν + 1)) :=
  if cl.card = 3 then {liftCl cl}
  else {insert (Fin.last ν, true) (liftCl cl), insert (Fin.last ν, false) (liftCl cl)}

/-- The padded formula. -/
def padForm (Φ : Finset (Clause ν)) : Finset (Clause (ν + 1)) := Φ.biUnion padCl

lemma padCl_card_le (cl : Clause ν) : (padCl cl).card ≤ 2 := by
  unfold padCl
  split_ifs
  · simp
  · exact Finset.card_le_two

lemma padForm_card_le (Φ : Finset (Clause ν)) : (padForm Φ).card ≤ 2 * Φ.card := by
  unfold padForm
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ cl ∈ Φ, (padCl cl).card ≤ ∑ _cl ∈ Φ, 2 := Finset.sum_le_sum (fun cl _ => padCl_card_le cl)
    _ = 2 * Φ.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma padCl_card {cl : Clause ν} (h : cl.card = 2 ∨ cl.card = 3) :
    ∀ cl' ∈ padCl cl, cl'.card = 3 := by
  intro cl' hcl'
  unfold padCl at hcl'
  split_ifs at hcl' with h3
  · rw [Finset.mem_singleton] at hcl'
    subst hcl'
    rw [card_liftCl]
    exact h3
  · have h2 : cl.card = 2 := by omega
    have key : ∀ s : Bool, (insert (Fin.last ν, s) (liftCl cl)).card = 3 := fun s => by
      have hh := Finset.card_insert_of_notMem (last_not_mem_lift cl s)
      rw [card_liftCl, h2] at hh
      exact hh
    rcases Finset.mem_insert.1 hcl' with rfl | h2'
    · exact key true
    · rw [Finset.mem_singleton] at h2'
      subst h2'
      exact key false

lemma padCl_dist {cl : Clause ν} (hd : ∀ l ∈ cl, ∀ l' ∈ cl, l.1 = l'.1 → l = l') :
    ∀ cl' ∈ padCl cl, ∀ l ∈ cl', ∀ l' ∈ cl', l.1 = l'.1 → l = l' := by
  have key : ∀ s : Bool, ∀ l ∈ insert ((Fin.last ν), s) (liftCl cl),
      ∀ l' ∈ insert ((Fin.last ν), s) (liftCl cl), l.1 = l'.1 → l = l' := by
    intro s l hl l' hl' h
    rcases Finset.mem_insert.1 hl with rfl | hl1 <;> rcases Finset.mem_insert.1 hl' with rfl | hl1'
    · rfl
    · exact absurd h.symm (lift_fst_ne_last hl1')
    · exact absurd h (lift_fst_ne_last hl1)
    · exact lift_dist hd l hl1 l' hl1' h
  intro cl' hcl'
  unfold padCl at hcl'
  split_ifs at hcl' with h3
  · rw [Finset.mem_singleton] at hcl'
    subst hcl'
    exact lift_dist hd
  · rcases Finset.mem_insert.1 hcl' with rfl | h2
    · exact key true
    · rw [Finset.mem_singleton] at h2
      subst h2
      exact key false

lemma padForm_card3 {Φ : Finset (Clause ν)} (hc : ∀ cl ∈ Φ, cl.card = 2 ∨ cl.card = 3) :
    ∀ cl' ∈ padForm Φ, cl'.card = 3 := by
  intro cl' h
  obtain ⟨cl, hcl, hm⟩ := Finset.mem_biUnion.1 h
  exact padCl_card (hc cl hcl) cl' hm

lemma padForm_dist {Φ : Finset (Clause ν)}
    (hd : ∀ cl ∈ Φ, ∀ l ∈ cl, ∀ l' ∈ cl, l.1 = l'.1 → l = l') :
    ∀ cl' ∈ padForm Φ, ∀ l ∈ cl', ∀ l' ∈ cl', l.1 = l'.1 → l = l' := by
  intro cl' h
  obtain ⟨cl, hcl, hm⟩ := Finset.mem_biUnion.1 h
  exact padCl_dist (hd cl hcl) cl' hm

/-! ### Satisfiability is preserved -/

/-- Extend an assignment by the value `b` on the new variable. -/
def ext1 (a : Fin ν → Bool) (b : Bool) : Fin (ν + 1) → Bool :=
  fun i => if h : i.val < ν then a ⟨i.val, h⟩ else b

lemma ext1_castSucc (a : Fin ν → Bool) (b : Bool) (j : Fin ν) :
    ext1 a b (Fin.castSucc j) = a j := by
  have h : (Fin.castSucc j).val < ν := j.2
  unfold ext1
  exact (dif_pos h).trans rfl

lemma ext1_last (a : Fin ν → Bool) (b : Bool) : ext1 a b (Fin.last ν) = b := by
  unfold ext1
  exact dif_neg (by simp)

lemma satClause_of_lift {a' : Fin (ν + 1) → Bool} {cl : Clause ν} {l : Fin (ν + 1) × Bool}
    (hl : l ∈ liftCl cl) (hs : a' l.1 = l.2) :
    SatClause (fun j => a' (Fin.castSucc j)) cl := by
  obtain ⟨i, b, hm, rfl⟩ := mem_liftCl.1 hl
  exact ⟨(i, b), hm, hs⟩

lemma mem_padCl_ne3 {cl : Clause ν} (h3 : ¬ cl.card = 3) (s : Bool) :
    insert (Fin.last ν, s) (liftCl cl) ∈ padCl cl := by
  unfold padCl
  rw [if_neg h3]
  cases s <;> simp

theorem sat_padForm (Φ : Finset (Clause ν)) : Sat (padForm Φ) ↔ Sat Φ := by
  constructor
  · rintro ⟨a', ha'⟩
    refine ⟨fun j => a' (Fin.castSucc j), ?_⟩
    intro cl hcl
    by_cases h3 : cl.card = 3
    · have hmem : liftCl cl ∈ padForm Φ :=
        Finset.mem_biUnion.2 ⟨cl, hcl, by unfold padCl; rw [if_pos h3]; exact Finset.mem_singleton_self _⟩
      obtain ⟨l, hl, hs⟩ := ha' _ hmem
      exact satClause_of_lift hl hs
    · obtain ⟨s, hs_def⟩ : ∃ s : Bool, s = !a' (Fin.last ν) := ⟨_, rfl⟩
      have hmem : insert (Fin.last ν, s) (liftCl cl) ∈ padForm Φ :=
        Finset.mem_biUnion.2 ⟨cl, hcl, mem_padCl_ne3 h3 s⟩
      obtain ⟨l, hl, hs⟩ := ha' _ hmem
      rcases Finset.mem_insert.1 hl with rfl | hl'
      · have hs' : a' (Fin.last ν) = s := hs
        rw [hs_def] at hs'
        exfalso
        revert hs'
        cases a' (Fin.last ν) <;> decide
      · exact satClause_of_lift hl' hs
  · rintro ⟨a, ha⟩
    refine ⟨ext1 a true, ?_⟩
    intro cl' hcl'
    obtain ⟨cl, hcl, hmem⟩ := Finset.mem_biUnion.1 hcl'
    obtain ⟨⟨i, b⟩, hlm, hab⟩ := ha cl hcl
    have hl : (Fin.castSucc i, b) ∈ liftCl cl := mem_liftCl.2 ⟨i, b, hlm, rfl⟩
    have hsat : ext1 a true (Fin.castSucc i) = b := by
      rw [ext1_castSucc]
      exact hab
    unfold padCl at hmem
    split_ifs at hmem with h3
    · rw [Finset.mem_singleton] at hmem
      subst hmem
      exact ⟨_, hl, hsat⟩
    · rcases Finset.mem_insert.1 hmem with rfl | hmem'
      · exact ⟨_, Finset.mem_insert_of_mem hl, hsat⟩
      · rw [Finset.mem_singleton] at hmem'
        subst hmem'
        exact ⟨_, Finset.mem_insert_of_mem hl, hsat⟩

end ShiftedGap

#print axioms ShiftedGap.sat_padForm
#print axioms ShiftedGap.padForm_card3

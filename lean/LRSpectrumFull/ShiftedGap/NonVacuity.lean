/-
# Non-vacuity of the hypotheses `hp`, `hw` of the S1 theorems.   STATUS: written, NOT compiled.

Seat LEAN_FIX1, 2026-12-27 (FIDELITY_G1S1 section 1.10 and recommended action 2).

Concrete `CNFData 3`: variables `0,1,2` get the primes `37, 41, 43` (all `>= 37`), and
* `exSat`   has the single clause `x0 or x1 or not x2` (three distinct variables): satisfiable;
* `exUnsat` has all eight sign patterns on `x0,x1,x2`: unsatisfiable.
Both satisfy `hp : forall i, 37 <= D.pi i` and `hw : every clause has exactly 3 literals`.
So `s1_semantic_unconditional` / `s1_semantic_rat` / `s1_gap_corollary` are applied to genuine inputs, and
the yes side (`GapYes R (1/32)`) and the no side (`GapNo R (1/(32 C))`) are each exercised.
-/
import Mathlib
import LRSpectrumFull.ShiftedGap.Unconditional

open Finset LonelyNP LonelyNPRegime

namespace ShiftedGap

open ShiftedHardness

/-- Three primes `>= 37`. -/
def ex3π (i : Fin 3) : ℕ := if i.val = 0 then 37 else if i.val = 1 then 41 else 43

lemma ex3π_prime (i : Fin 3) : (ex3π i).Prime := by
  unfold ex3π
  split_ifs <;> norm_num

lemma ex3π_ge (i : Fin 3) : 37 ≤ ex3π i := by
  unfold ex3π
  split_ifs <;> omega

lemma ex3π_inj : Function.Injective ex3π := by
  intro i j h
  apply Fin.ext
  unfold ex3π at h
  have hi := i.2
  have hj := j.2
  split_ifs at h <;> omega

/-- The `CNFData 3` with a given clause set. -/
def mk3 (Φ : Finset (Clause 3)) (hne : ∀ C ∈ Φ, C.Nonempty)
    (hd : ∀ C ∈ Φ, ∀ l ∈ C, ∀ l' ∈ C, l.1 = l'.1 → l = l') : CNFData 3 where
  π := ex3π
  hprime := ex3π_prime
  hge3 := fun i => by have := ex3π_ge i; omega
  hinj := ex3π_inj
  Φ := Φ
  hne := hne
  hdist := hd

/-! ### A satisfiable example -/

def exCl : Clause 3 := {((0 : Fin 3), true), ((1 : Fin 3), true), ((2 : Fin 3), false)}

lemma exCl_card : exCl.card = 3 := by
  first
  | decide
  | rfl
  | simp [exCl]

lemma exCl_dist : ∀ l ∈ exCl, ∀ l' ∈ exCl, l.1 = l'.1 → l = l' := by
  first
  | decide
  | (intro l hl l' hl' h
     simp only [exCl, Finset.mem_insert, Finset.mem_singleton] at hl hl'
     rcases hl with rfl | rfl | rfl <;> rcases hl' with rfl | rfl | rfl <;>
       first | rfl | (exfalso; revert h; decide))

lemma exCl_ne : exCl.Nonempty := ⟨((0 : Fin 3), true), by simp [exCl]⟩

def exSat : CNFData 3 :=
  mk3 {exCl}
    (fun C hC => by
      have : C = exCl := Finset.mem_singleton.1 hC
      subst this; exact exCl_ne)
    (fun C hC => by
      have : C = exCl := Finset.mem_singleton.1 hC
      subst this; exact exCl_dist)

theorem exSat_hp : ∀ i, 37 ≤ exSat.π i := fun i => ex3π_ge i

theorem exSat_hw : ∀ C ∈ exSat.Φ, C.card = 3 := by
  intro C hC
  have h : C ∈ ({exCl} : Finset (Clause 3)) := hC
  have : C = exCl := Finset.mem_singleton.1 h
  subst this
  exact exCl_card

theorem exSat_sat : Sat exSat.Φ := by
  refine ⟨fun _ => true, ?_⟩
  intro C hC
  have h : C ∈ ({exCl} : Finset (Clause 3)) := hC
  have : C = exCl := Finset.mem_singleton.1 h
  subst this
  exact ⟨((0 : Fin 3), true), by simp [exCl], rfl⟩

/-! ### An unsatisfiable example: all eight sign patterns -/

def allSigns : Finset (Clause 3) :=
  (Finset.univ : Finset (Fin 3 → Bool)).image
    (fun s => (Finset.univ : Finset (Fin 3)).image (fun i => (i, s i)))

lemma sign_inj (s : Fin 3 → Bool) : Function.Injective (fun i : Fin 3 => (i, s i)) :=
  fun i j h => congrArg Prod.fst h

lemma allSigns_card : ∀ C ∈ allSigns, C.card = 3 := by
  intro C hC
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hC
  rw [Finset.card_image_of_injective _ (sign_inj s)]
  simp

lemma allSigns_ne : ∀ C ∈ allSigns, C.Nonempty := by
  intro C hC
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hC
  exact ⟨((0 : Fin 3), s 0), Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩⟩

lemma allSigns_dist : ∀ C ∈ allSigns, ∀ l ∈ C, ∀ l' ∈ C, l.1 = l'.1 → l = l' := by
  intro C hC l hl l' hl' h
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hC
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hl'
  have hij : i = j := h
  subst hij
  rfl

def exUnsat : CNFData 3 := mk3 allSigns allSigns_ne allSigns_dist

theorem exUnsat_hp : ∀ i, 37 ≤ exUnsat.π i := fun i => ex3π_ge i

theorem exUnsat_hw : ∀ C ∈ exUnsat.Φ, C.card = 3 := allSigns_card

theorem exUnsat_not_sat : ¬ Sat exUnsat.Φ := by
  rintro ⟨a, ha⟩
  have hC : ((Finset.univ : Finset (Fin 3)).image (fun i => (i, !a i))) ∈ allSigns :=
    Finset.mem_image.2 ⟨fun i => !a i, Finset.mem_univ _, rfl⟩
  obtain ⟨l, hl, hs⟩ := ha _ hC
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hl
  have hs' : a i = !a i := hs
  cases hb : a i <;> simp [hb] at hs'

/-! ### The S1 theorems on these inputs -/

theorem s1_nonvacuous_yes (C : ℕ) (hC : 2 ≤ C) :
    ∃ R : Finset (ℕ × ℝ), WellFormed R ∧ GapYes R (1 / 32) := by
  obtain ⟨R, W, -⟩ := s1_semantic_unconditional exSat exSat_hp exSat_hw C hC
  exact ⟨R, W.wf, W.yes exSat_sat⟩

theorem s1_nonvacuous_no (C : ℕ) (hC : 2 ≤ C) :
    ∃ R : Finset (ℕ × ℝ), WellFormed R ∧ GapNo R (1 / (32 * (C : ℝ))) := by
  obtain ⟨R, W, -⟩ := s1_semantic_unconditional exUnsat exUnsat_hp exUnsat_hw C hC
  exact ⟨R, W.wf, W.no exUnsat_not_sat⟩

end ShiftedGap

#print axioms ShiftedGap.exSat_sat
#print axioms ShiftedGap.exUnsat_not_sat
#print axioms ShiftedGap.s1_nonvacuous_yes
#print axioms ShiftedGap.s1_nonvacuous_no

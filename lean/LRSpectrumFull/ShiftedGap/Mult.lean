import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.ShiftedHardness.ShiftCNFSys
import LRSpectrumFull.ShiftedGap.Runners
import LRSpectrumFull.ShiftedGap.S1
import LRSpectrumFull.ShiftedGap.MultCount
import LRSpectrumFull.ShiftedGap.MultClause
import LRSpectrumFull.ShiftedGap.MultUnary
import LRSpectrumFull.ShiftedGap.MultStruct

/-!
# Theorem M1: multiplier existence for the class system of a 3-CNF formula

Seat LEAN_S1B, 2026-12-26.  STATUS: written, NOT compiled.

`exists_cnfMult`: for `D : CNFData ν` with every prime `π i ≥ 37` and every clause of exactly three
literals (hence three distinct variables, by `CNFData.hdist`) there are multipliers `cc` with `CnfMult D cc`
(`CnfMult` is the structure of `S1.lean`: valid multipliers, distinct per modulus, goodness `≥ 1/32` at every
solution).

Method.  For every class `y`, `tGood D y` is the set of good multipliers for `y` (`GoodMult`).  For each modulus
`Q` the classes with that modulus are matched injectively into their good sets by Hall's theorem
(`exists_assign`):
* `Q = π i` prime: the unary classes; Hall's condition is `hall_unary` (the report's argument);
* `Q = qC C` for a clause: at most 8 classes share `Q` (`card_clauses_same_q`) and each has at least 8 good
  multipliers (`tGood_clause`, from `exists_good_clause`), so Hall's condition is trivial.
The per-modulus choices are glued by `choose`.
-/

open Finset LonelyNP LonelyNPRegime
open scoped Classical

namespace ShiftedGap

open ShiftedHardness

/-- `c` is a good multiplier for the class `y`. -/
abbrev GoodMult {ν : ℕ} (D : CNFData ν) (y : ℤ × ℕ) (c : ℕ) : Prop :=
  1 ≤ c ∧ c < y.2 ∧ Nat.Coprime c y.2 ∧
    ∀ x : ℤ, SolvesS (cnfS D) x → (1 : ℝ) / 32 ≤ dist1 ((c : ℝ) * ((x : ℝ) - y.1) / y.2)

/-- The set of good multipliers of a class. -/
noncomputable def tGood {ν : ℕ} (D : CNFData ν) (y : ℤ × ℕ) : Finset ℕ :=
  (Finset.range y.2).filter (fun c => GoodMult D y c)

lemma mem_tGood {ν : ℕ} (D : CNFData ν) (y : ℤ × ℕ) (c : ℕ) :
    c ∈ tGood D y ↔ GoodMult D y c := by
  unfold tGood
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨h.2.1, h⟩

/-- A clause class has at least 8 good multipliers. -/
lemma tGood_clause {ν : ℕ} (D : CNFData ν) (hp : ∀ i, 37 ≤ D.π i)
    (hw : ∀ C ∈ D.Φ, C.card = 3) (C : Clause ν) (hC : C ∈ D.Φ) :
    8 ≤ (tGood D ((D.rC C : ℤ), D.qC C)).card := by
  obtain ⟨i, j, k, hij, hik, hjk, hq⟩ := clause_three D C hC (hw C hC)
  have key := exists_good_clause (D.qC C) (D.π i) (D.π j) (D.π k) hq (D.hprime i) (D.hprime j)
    (D.hprime k) (hp i) (hp j) (hp k) (fun h => hij (D.hinj h)) (fun h => hik (D.hinj h))
    (fun h => hjk (D.hinj h)) (D.rC C : ℤ)
  refine key.trans (Finset.card_le_card ?_)
  intro c hc
  rw [Finset.mem_filter, Finset.mem_range] at hc
  obtain ⟨hcQ, hc1, hcop, hcd⟩ := hc
  rw [mem_tGood]
  refine ⟨hc1, hcQ, hcop, fun x hx => ?_⟩
  have hmem := clause_mem_cnfS D C hC
  have hxn : ¬ x ≡ (D.rC C : ℤ) [ZMOD (D.qC C : ℤ)] := hx _ hmem
  exact hcd x (res12_of_solves D hx i) (res12_of_solves D hx j) (res12_of_solves D hx k) hxn

/-- Injective choice of good multipliers for the classes with a given modulus `Q`. -/
theorem exists_assign {ν : ℕ} (D : CNFData ν) (hp : ∀ i, 37 ≤ D.π i)
    (hw : ∀ C ∈ D.Φ, C.card = 3) (Q : ℕ) :
    ∃ g : ℤ × ℕ → ℕ, (∀ y ∈ cnfS D, y.2 = Q → g y ∈ tGood D y) ∧
      Set.InjOn g (↑((cnfS D).filter (fun y => y.2 = Q)) : Set (ℤ × ℕ)) := by
  have hhall : ∀ s : Finset (ℤ × ℕ), s ⊆ (cnfS D).filter (fun y => y.2 = Q) →
      s.card ≤ (s.biUnion (tGood D)).card := by
    intro s hs
    by_cases hne : s.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]; simp
    obtain ⟨y0, hy0⟩ := hne
    have hy0' := Finset.mem_filter.1 (hs hy0)
    have hcase : (∃ i, Q = D.π i) ∨ (∃ C0 ∈ D.Φ, Q = D.qC C0) := by
      rcases cnfS_cases D hy0'.1 with ⟨i, hi⟩ | ⟨i, r, -, -, hi⟩ | ⟨C0, hC0, hi⟩
      · left; refine ⟨i, ?_⟩; rw [← hy0'.2, hi]
      · left; refine ⟨i, ?_⟩; rw [← hy0'.2, hi]
      · right; refine ⟨C0, hC0, ?_⟩; rw [← hy0'.2, hi]
    rcases hcase with ⟨i, hQ⟩ | ⟨C0, hC0, hQ⟩
    · -- unary classes of the prime `π i`
      subst hQ
      have hTi : ∀ y ∈ (cnfS D).filter (fun y => y.2 = D.π i),
          y.2 = D.π i ∧ 0 ≤ y.1 ∧ y.1 < (D.π i : ℤ) ∧ y.1 ≠ 1 ∧ y.1 ≠ 2 := by
        intro y hy
        have hy' := Finset.mem_filter.1 hy
        exact ⟨hy'.2, unary_idx D hw i y hy'.1 hy'.2⟩
      have h1 := hall_unary (D.π i) (D.hprime i) (hp i) _ hTi s hs
      refine h1.trans (Finset.card_le_card ?_)
      intro c hc
      obtain ⟨y, hy, hcy⟩ := Finset.mem_biUnion.1 hc
      rw [Finset.mem_biUnion]
      refine ⟨y, hy, ?_⟩
      have hy' := Finset.mem_filter.1 (hs hy)
      rw [Finset.mem_filter, Finset.mem_Ico] at hcy
      obtain ⟨⟨hc1, hc2⟩, hnb⟩ := hcy
      rw [mem_tGood]
      refine ⟨hc1, ?_, ?_, fun x hx => ?_⟩
      · rw [hy'.2]; exact hc2
      · rw [hy'.2]
        exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (D.hprime i)).2
          (Nat.not_dvd_of_pos_of_lt (by omega) hc2))
      · rw [hy'.2]
        exact ugood_dist (D.π i) (D.hprime i).pos y.1 c x (res12_of_solves D hx i) hnb
    · -- clause classes of the modulus `qC C0`
      have hsubI : (cnfS D).filter (fun y => y.2 = Q) ⊆
          (D.Φ.filter (fun C => D.qC C = Q)).image (fun C => ((D.rC C : ℤ), D.qC C)) := by
        intro y hy
        have hy' := Finset.mem_filter.1 hy
        obtain ⟨C, hC, hyC⟩ := clause_of_mod D hw C0 hC0 y hy'.1 (by rw [hy'.2]; exact hQ)
        rw [Finset.mem_image]
        refine ⟨C, Finset.mem_filter.2 ⟨hC, ?_⟩, hyC.symm⟩
        have h2 := hy'.2
        rw [hyC] at h2
        exact h2
      have hTcard : ((cnfS D).filter (fun y => y.2 = Q)).card ≤ 8 :=
        (Finset.card_le_card hsubI).trans (Finset.card_image_le.trans (card_clauses_same_q D hw Q))
      obtain ⟨C, hC, hyC⟩ := clause_of_mod D hw C0 hC0 y0 hy0'.1 (by rw [hy0'.2]; exact hQ)
      have h8 : 8 ≤ (tGood D y0).card := by
        rw [hyC]; exact tGood_clause D hp hw C hC
      calc s.card ≤ ((cnfS D).filter (fun y => y.2 = Q)).card := Finset.card_le_card hs
        _ ≤ 8 := hTcard
        _ ≤ (tGood D y0).card := h8
        _ ≤ (s.biUnion (tGood D)).card :=
          Finset.card_le_card (Finset.subset_biUnion_of_mem (tGood D) hy0)
  obtain ⟨g, hg1, hg2⟩ := hall_assign ((cnfS D).filter (fun y => y.2 = Q)) (tGood D) hhall
  exact ⟨g, fun y hy hyQ => hg1 y (Finset.mem_filter.2 ⟨hy, hyQ⟩), hg2⟩

/-- **M1.**  Multipliers exist for the class system of a normalised 3-CNF formula. -/
theorem exists_cnfMult {ν : ℕ} (D : CNFData ν) (hp : ∀ i, 37 ≤ D.π i)
    (hw : ∀ C ∈ D.Φ, C.card = 3) : ∃ cc : ℤ × ℕ → ℕ, CnfMult D cc := by
  choose gq hgq1 hgq2 using fun Q : ℕ => exists_assign D hp hw Q
  refine ⟨fun y => gq y.2 y, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    have h := (mem_tGood D y _).1 (hgq1 y.2 y hy rfl)
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro y hy y' hy' hq hc
    have hyT : y ∈ (cnfS D).filter (fun z => z.2 = y.2) := Finset.mem_filter.2 ⟨hy, rfl⟩
    have hy'T : y' ∈ (cnfS D).filter (fun z => z.2 = y.2) := Finset.mem_filter.2 ⟨hy', hq.symm⟩
    have hc2 : gq y.2 y = gq y'.2 y' := hc
    rw [← hq] at hc2
    exact hgq2 y.2 (Finset.mem_coe.2 hyT) (Finset.mem_coe.2 hy'T) hc2
  · intro x hx y hy
    exact ((mem_tGood D y _).1 (hgq1 y.2 y hy rfl)).2.2.2 x hx

end ShiftedGap

import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.ShiftedHardness.ShiftCNFSys
import LRSpectrumFull.ShiftedGap.Defs
import LRSpectrumFull.ShiftedGap.Runners
import LRSpectrumFull.ShiftedGap.Distinct
import LRSpectrumFull.ShiftedGap.Core
import LRSpectrumFull.ShiftedGap.Decoder
import LRSpectrumFull.ShiftedGap.DecoderNum

/-!
# Theorem S1, existence/semantic form, for the class system of a 3-CNF formula (NOT a reduction)

Seat LEAN_S1, 2026-12-26.  STATUS: written, NOT compiled.

For `D : CNFData ν` (classes of `ShiftedHardness.cnfS`, modulus `cnfL D = ∏ π i`) and multipliers `cc`
satisfying `CnfMult D cc` (validity, distinct per modulus, goodness `≥ 1/32` at solutions), every `C ≥ 2`
gives a runner set `R` with

* well formed (positive, pairwise distinct speeds),
* `|R| ≤ |cnfS D| + J`, `J = 256 C (4 (log₂ C + 1) + 40) = O(C log C)`,
* all speeds `< (8C + J) · ∏ π i`,
* `Sat D.Φ → ML ≥ 1/32` and `¬ Sat D.Φ → ML < 1/(32 C)` (`GapWitness`).

Not here (see MISSING.md): existence of the multipliers `cc` (Hall / counting for primes ≥ 37), the
normalisation of formulas (`hw`: at least two literals; three distinct variables), the polynomial-time map.

Reading: `s1_semantic` asserts the EXISTENCE of a well-formed runner set `R` with the stated size, level and speed bounds,
`Sat -> ML(R) >= 1/32`, `not Sat -> ML(R) < 1/(32 C)`.  Classically this is equivalent to the existence of a small yes set and a
small no set (the yes set `{(1,0)}` is trivial); it contains no computability and no running time.  The hardness content of S1
(a polynomial-time map from formulas to `R`) is NOT in Lean (LEAN_FIX1/MISSING.md, item S1-PT).
-/

open Finset LonelyNP LonelyNPRegime
open scoped Int

namespace ShiftedGap

open ShiftedHardness

/-- Hypotheses on the multipliers of the class system of a formula. -/
structure CnfMult {ν : ℕ} (D : CNFData ν) (cc : ℤ × ℕ → ℕ) : Prop where
  mult : ∀ y ∈ cnfS D, 1 ≤ cc y ∧ cc y < y.2 ∧ Nat.Coprime (cc y) y.2
  inj : ∀ y ∈ cnfS D, ∀ y' ∈ cnfS D, y.2 = y'.2 → cc y = cc y' → y = y'
  good : ∀ x : ℤ, SolvesS (cnfS D) x → ∀ y ∈ cnfS D,
    (1 : ℝ) / 32 ≤ dist1 ((cc y : ℝ) * ((x : ℝ) - y.1) / y.2)

lemma cnfL_pos {ν : ℕ} (D : CNFData ν) : 0 < cnfL D :=
  Finset.prod_pos (fun i _ => (D.hprime i).pos)

lemma shSys_cnf {ν : ℕ} (D : CNFData ν) {cc : ℤ × ℕ → ℕ} (hm : CnfMult D cc) :
    ShSys (cnfL D) (cnfS D) cc (1 / 32) where
  pos := fun y hy =>
    ⟨by have := (LonelyNPPin.cnfSys_mod D y hy).1; omega, (LonelyNPPin.cnfSys_mod D y hy).2⟩
  mult := hm.mult
  cons := cons_of_inj hm.inj
  good := hm.good

/-- Semantic gap statement for the formula with an arbitrary decoder. -/
theorem s1_cnf_core {ν : ℕ} (D : CNFData ν) {cc : ℤ × ℕ → ℕ} (hm : CnfMult D cc)
    (ks : Finset ℕ) (φ : ℕ → ℝ) (ρ δN : ℝ) (hks : ∀ k ∈ ks, 1 ≤ k)
    (hφ : ∀ k ∈ ks, (1 : ℝ) / 32 ≤ dist1 (φ k)) (hρ : ρ ≤ δN) (hdec : DecCover ks φ ρ δN) :
    GapWitness (1 / 32) δN (Sat D.Φ) ((cnfS D).card + ks.card)
      (runners (cnfL D) cc (cnfS D) ks φ) := by
  have W := s1_core (cnfL D) (cnfL_pos D) (shSys_cnf D hm) ks φ ρ δN hks hφ hρ hdec
  exact ⟨W.wf, W.card_le, fun h => W.yes ((cnf_sat_iff D).1 h),
    fun h => W.no (fun h' => h ((cnf_sat_iff D).2 h'))⟩

/-- **Theorem S1, existence form (conditional on `CnfMult D cc`; no complexity claim).**  For every `C ≥ 2`: yes level `1/32`, no level `1/(32 C)`,
`n ≤ |cnfS D| + 256 C (4 (log₂ C + 1) + 40)` runners, every speed below `(8C + J) ∏ π i`. -/
theorem s1_semantic {ν : ℕ} (D : CNFData ν) {cc : ℤ × ℕ → ℕ} (hm : CnfMult D cc) (C : ℕ)
    (hC : 2 ≤ C) :
    ∃ R : Finset (ℕ × ℝ),
      GapWitness (1 / 32) (1 / (32 * (C : ℝ))) (Sat D.Φ)
        ((cnfS D).card + 256 * C * (4 * (Nat.log 2 C + 1) + 40)) R ∧
      (∀ r ∈ R, r.1 < (8 * C + 256 * C * (4 * (Nat.log 2 C + 1) + 40)) * cnfL D) := by
  obtain ⟨L', hL'⟩ : ∃ L' : ℕ, L' = 4 * (Nat.log 2 C + 1) + 40 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L' := by omega
  have hmul : 256 * C * 1 ≤ 256 * C * L' := Nat.mul_le_mul_left _ hL1
  have hJ4 : (256 * C * L') / 4 = 64 * C * L' :=
    Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
  have hL : (16897 : ℝ) * (C : ℝ) ^ 2 * (L' : ℝ) < 2 ^ L' := by
    rw [hL']; exact decoder_L C hC
  have hnum : (2 * (32 * C * (8 * C + 256 * C * L')) + 1) * (256 * C - 4) ^ ((256 * C * L') / 4) <
      (256 * C) ^ ((256 * C * L') / 4) := by
    rw [hJ4]
    exact decoder_num C L' (64 * C * L') hC hL1 rfl hL
  obtain ⟨φ, hφ1, hφ2⟩ := decoder_exists C (8 * C) (256 * C) (32 * C * (8 * C + 256 * C * L'))
    (256 * C * L') hC rfl rfl rfl (by omega) hnum
  have hks1 : ∀ k ∈ Finset.Ico (8 * C) (8 * C + 256 * C * L'), 1 ≤ k := by
    intro k hk
    have := (Finset.mem_Ico.1 hk).1
    omega
  have W := s1_cnf_core D hm (Finset.Ico (8 * C) (8 * C + 256 * C * L')) φ
    (1 / (32 * (C : ℝ))) (1 / (32 * (C : ℝ))) hks1 hφ1 le_rfl hφ2
  refine ⟨runners (cnfL D) cc (cnfS D) (Finset.Ico (8 * C) (8 * C + 256 * C * L')) φ, ?_, ?_⟩
  · refine ⟨W.wf, ?_, W.yes, W.no⟩
    have := W.card_le
    rw [Nat.card_Ico] at this
    rw [← hL']
    omega
  · have hS' : ∀ y ∈ cnfS D, 0 < y.2 ∧ y.2 ∣ cnfL D ∧ cc y < y.2 := fun y hy =>
      ⟨((shSys_cnf D hm).pos y hy).1, ((shSys_cnf D hm).pos y hy).2, (hm.mult y hy).2.1⟩
    have := runners_speed_lt (cnfL D) (cnfL_pos D) cc (cnfS D)
      (Finset.Ico (8 * C) (8 * C + 256 * C * L')) φ (8 * C + 256 * C * L') hS' (by omega)
      (fun k hk => (Finset.mem_Ico.1 hk).2)
    rw [← hL']
    exact this

/-- Consequence for approximation: a factor-`α` approximation with `α ≤ C` decides satisfiability by the
test `1/32 ≤ α x`. Abstract implication about exact ML values; no algorithm is asserted. -/
theorem s1_approx_decides {ν : ℕ} (D : CNFData ν) {cc : ℤ × ℕ → ℕ} (hm : CnfMult D cc) (C : ℕ)
    (hC : 2 ≤ C) :
    ∃ R : Finset (ℕ × ℝ), WellFormed R ∧
      ∀ (α m x : ℝ), ShiftedHardness.IsMLS (speedsOf R) (phaseOf R) m → 0 < α → α ≤ C →
        ApproxBelow α m x →
          (Sat D.Φ → (1 : ℝ) / 32 ≤ α * x) ∧ (¬ Sat D.Φ → α * x < 1 / 32) := by
  obtain ⟨R, W, -⟩ := s1_semantic D hm C hC
  refine ⟨R, W.wf, ?_⟩
  intro α m x hmL hα hαC hx
  have hCpos : (0 : ℝ) < C := by
    have : (2 : ℝ) ≤ C := by exact_mod_cast hC
    linarith
  have hαd : α * (1 / (32 * (C : ℝ))) ≤ 1 / 32 := by
    have hCne : (C : ℝ) ≠ 0 := hCpos.ne'
    have e : α * (1 / (32 * (C : ℝ))) = (α / C) / 32 := by
      first
      | (field_simp; ring)
      | field_simp
    rw [e]
    have : α / C ≤ 1 := by rw [div_le_one hCpos]; exact hαC
    linarith
  exact approx_decides W hmL hα hαd hx

/-! ### Size bounds as semantic statements -/

lemma card_cnfS_le {ν : ℕ} (D : CNFData ν) (Pm : ℕ) (hP : ∀ i, D.π i ≤ Pm) :
    (cnfS D).card ≤ ν + ν * Pm + D.Φ.card := by
  unfold cnfS LonelyNPPin.cnfSys
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : (D.Z.image (fun p => ((0 : ℤ), p))).card ≤ ν := by
    refine Finset.card_image_le.trans ?_
    unfold CNFData.Z
    exact Finset.card_image_le.trans (by simp)
  have h2 : D.X.card ≤ ν * Pm + D.Φ.card := by
    unfold CNFData.X
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ Finset.card_image_le)
    refine Finset.card_biUnion_le.trans ?_
    have h3 : ∀ i : Fin ν,
        ((Finset.Icc 3 (D.π i - 1)).image (fun r : ℕ => ((r : ℤ), D.π i))).card ≤ Pm := by
      intro i
      refine Finset.card_image_le.trans ?_
      rw [Nat.card_Icc]
      have := hP i
      omega
    calc ∑ i : Fin ν, ((Finset.Icc 3 (D.π i - 1)).image (fun r : ℕ => ((r : ℤ), D.π i))).card
        ≤ ∑ _i : Fin ν, Pm := Finset.sum_le_sum (fun i _ => h3 i)
      _ = ν * Pm := by simp
  omega

lemma cnfL_le {ν : ℕ} (D : CNFData ν) (Pm : ℕ) (hP : ∀ i, D.π i ≤ Pm) : cnfL D ≤ Pm ^ ν := by
  unfold cnfL
  exact (Finset.prod_le_pow_card Finset.univ D.π Pm (fun i _ => hP i)).trans (by simp)

/-- The runner count is `O(C log C)` once the number of classes is at most `C` (e.g. `C = (ν+μ)^3`
dominates `Σ π i + μ` when the primes are polynomially bounded): `n ≤ 11265 · C · (log₂ C + 1)`. -/
lemma size_bound_log (cardS C : ℕ) (h : cardS ≤ C) :
    cardS + 256 * C * (4 * (Nat.log 2 C + 1) + 40) ≤ 11265 * C * (Nat.log 2 C + 1) := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = Nat.log 2 C + 1 := ⟨_, rfl⟩
  rw [← ha]
  have ha1 : 1 ≤ a := by omega
  have h1 : C * 1 ≤ C * a := Nat.mul_le_mul_left C ha1
  nlinarith [h1]

end ShiftedGap

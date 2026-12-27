import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.ShiftedHardness.ShiftCNFSys
import LRSpectrumFull.ShiftedGap.S1
import LRSpectrumFull.ShiftedGap.Mult
import LRSpectrumFull.ShiftedGap.Denoms
import LRSpectrumFull.ShiftedGap.DecoderGrid

/-!
# Theorem S1, existence form, unconditional (no complexity claim)

Seat LEAN_S1B, 2026-12-26.  STATUS: written, NOT compiled.

`s1_semantic_unconditional`: `s1_semantic` of `S1.lean` with the multiplier hypothesis `CnfMult D cc` discharged by
`exists_cnfMult` (Mult.lean).  The only hypotheses are the formula normalisation: every prime `π i ≥ 37` and
every clause has exactly three literals (`CNFData.hdist` then gives three distinct variables).

`s1_semantic_rat`: the same, with the extra statement that every phase of `R` is `z / (L · 256 C)`, `L = ∏ π i`
(MISSING M2; the decoder grid comes from `decoder_exists_grid`, a copy of `decoder_exists`).

`s1_gap_corollary`: the packaging of MISSING M2 (`s1_corollary` there): runner count `≤ 11265 C (log₂ C + 1)`
whenever `|cnfS D| ≤ C`.
-/

open Finset LonelyNP LonelyNPRegime
open scoped Int

namespace ShiftedGap

open ShiftedHardness

/-- **Theorem S1, existence form, with phase denominators** (phases are `z/(L 256 C)`; the numerator and denominator have polynomially many bits but exponential value; no computability). -/
theorem s1_semantic_rat {ν : ℕ} (D : CNFData ν) (hp : ∀ i, 37 ≤ D.π i)
    (hw : ∀ C ∈ D.Φ, C.card = 3) (C : ℕ) (hC : 2 ≤ C) :
    ∃ R : Finset (ℕ × ℝ),
      GapWitness (1 / 32) (1 / (32 * (C : ℝ))) (Sat D.Φ)
        ((cnfS D).card + 256 * C * (4 * (Nat.log 2 C + 1) + 40)) R ∧
      (∀ r ∈ R, r.1 < (8 * C + 256 * C * (4 * (Nat.log 2 C + 1) + 40)) * cnfL D) ∧
      (∀ r ∈ R, ∃ z : ℤ, r.2 = (z : ℝ) / ((cnfL D * (256 * C) : ℕ) : ℝ)) := by
  obtain ⟨cc, hm⟩ := exists_cnfMult D hp hw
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
  obtain ⟨φ, hgrid, hφ1, hφ2⟩ := decoder_exists_grid C (8 * C) (256 * C)
    (32 * C * (8 * C + 256 * C * L')) (256 * C * L') hC rfl rfl rfl (by omega) hnum
  have hks1 : ∀ k ∈ Finset.Ico (8 * C) (8 * C + 256 * C * L'), 1 ≤ k := by
    intro k hk
    have := (Finset.mem_Ico.1 hk).1
    omega
  have W := s1_cnf_core D hm (Finset.Ico (8 * C) (8 * C + 256 * C * L')) φ
    (1 / (32 * (C : ℝ))) (1 / (32 * (C : ℝ))) hks1 hφ1 le_rfl hφ2
  have hS' : ∀ y ∈ cnfS D, 0 < y.2 ∧ y.2 ∣ cnfL D ∧ cc y < y.2 := fun y hy =>
    ⟨((shSys_cnf D hm).pos y hy).1, ((shSys_cnf D hm).pos y hy).2, (hm.mult y hy).2.1⟩
  refine ⟨runners (cnfL D) cc (cnfS D) (Finset.Ico (8 * C) (8 * C + 256 * C * L')) φ,
    ?_, ?_, ?_⟩
  · refine ⟨W.wf, ?_, W.yes, W.no⟩
    have := W.card_le
    rw [Nat.card_Ico] at this
    rw [← hL']
    omega
  · have := runners_speed_lt (cnfL D) (cnfL_pos D) cc (cnfS D)
      (Finset.Ico (8 * C) (8 * C + 256 * C * L')) φ (8 * C + 256 * C * L') hS' (by omega)
      (fun k hk => (Finset.mem_Ico.1 hk).2)
    rw [← hL']
    exact this
  · exact runners_phase_rat (cnfL D) (256 * C) (cnfL_pos D) (by omega) cc (cnfS D)
      (fun y hy => ⟨(hS' y hy).1, (hS' y hy).2.1⟩) _ φ (fun k _ => hgrid k)

/-- **Theorem S1 (existence form), unconditional.**  Hypotheses: primes `>= 37`, exactly three literals per clause (non-vacuous: `NonVacuity.exSat`, `exUnsat`). Existence of `R` only.  Derived from `s1_semantic_rat` (which does not use the
proof of `s1_semantic` of `S1.lean`; see the note on `rw [hL'] at this` in MANIFEST.md). -/
theorem s1_semantic_unconditional {ν : ℕ} (D : CNFData ν) (hp : ∀ i, 37 ≤ D.π i)
    (hw : ∀ C ∈ D.Φ, C.card = 3) (C : ℕ) (hC : 2 ≤ C) :
    ∃ R : Finset (ℕ × ℝ),
      GapWitness (1 / 32) (1 / (32 * (C : ℝ))) (Sat D.Φ)
        ((cnfS D).card + 256 * C * (4 * (Nat.log 2 C + 1) + 40)) R ∧
      (∀ r ∈ R, r.1 < (8 * C + 256 * C * (4 * (Nat.log 2 C + 1) + 40)) * cnfL D) := by
  obtain ⟨R, h1, h2, -⟩ := s1_semantic_rat D hp hw C hC
  exact ⟨R, h1, h2⟩

/-- Approximation consequence, unconditional (same proof as `s1_approx_decides`). -/
theorem s1_approx_decides_unconditional {ν : ℕ} (D : CNFData ν) (hp : ∀ i, 37 ≤ D.π i)
    (hw : ∀ C ∈ D.Φ, C.card = 3) (C : ℕ) (hC : 2 ≤ C) :
    ∃ R : Finset (ℕ × ℝ), WellFormed R ∧
      ∀ (α m x : ℝ), ShiftedHardness.IsMLS (speedsOf R) (phaseOf R) m → 0 < α → α ≤ C →
        ApproxBelow α m x →
          (Sat D.Φ → (1 : ℝ) / 32 ≤ α * x) ∧ (¬ Sat D.Φ → α * x < 1 / 32) := by
  obtain ⟨R, W, -⟩ := s1_semantic_unconditional D hp hw C hC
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

/-- The packaging of MISSING M2: with `|cnfS D| ≤ C` the runner count is `≤ 11265 C (log₂ C + 1)`.
NOTE: the gap factor is `C >= |cnfS D|` (>= sum of the primes), so it GROWS with the formula; this is not a constant-factor gap. See `S1Normalised.s1_semantic_normalised` for the polynomial size link. -/
theorem s1_gap_corollary {ν : ℕ} (D : CNFData ν) (hp : ∀ i, 37 ≤ D.π i)
    (hw : ∀ C ∈ D.Φ, C.card = 3) (C : ℕ) (hC : 2 ≤ C) (hcard : (cnfS D).card ≤ C) :
    ∃ R : Finset (ℕ × ℝ),
      GapWitness (1 / 32) (1 / (32 * (C : ℝ))) (Sat D.Φ) (11265 * C * (Nat.log 2 C + 1)) R := by
  obtain ⟨R, W, -⟩ := s1_semantic_unconditional D hp hw C hC
  exact ⟨R, ⟨W.wf, W.card_le.trans (size_bound_log _ C hcard), W.yes, W.no⟩⟩

end ShiftedGap

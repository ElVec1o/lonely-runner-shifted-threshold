import LRSpectrumFull.ShiftedHardness.ShiftCNFParams
import LRSpectrumFull.ShiftedHardness2.ShiftA0
import LRSpectrumFull.ShiftedHardness2.ShiftSPM

/-!
# Headline: two-sided gap at `1/(n+1)` for the explicit shifted instance (two-sided delta of Route R)

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  A continuous-integration build of this file is pending (see the repository README).  Mathematical source: the two-sided main theorem of the paper.  The configuration and the case analysis are Poliakova's;
Route R, Lemma L and the two-sided dichotomy are ours.

For `D : CNFData ν` and `M` with `CnfHyp D M`, the speeds are those of `shInst D M` (unchanged) and the
shifts are `shShift2 D M`: the shifts of `shShift D M` with the anchor shifts replaced by `polShE`
(speed `2` moved by `+ε`, speed `2M-2` by `-ε`, and speed `M-3` by `-ε` when it is a rephased `96 b`),
`ε = 1/(8M²)`.  `shShift2` is defined without any reference to satisfiability.

* `cnf_shifted_two_sided`: `|V| + 1 = M`; if `Φ` is satisfiable the maximal loneliness is exactly
  `1/M + 1/(8M²)`; if not, no time is `(1/M - 1/(8M²))`-lonely.
* `cnf_shifted_strict`: `ML > 1/M` iff `Φ` satisfiable (strict form); `cnf_shifted_nonstrict`: `ML ≥ 1/M` iff.
* `polE_isML`: the perturbed anchor alone has maximal loneliness exactly `1/M + ε`.
NOT formalised: polynomial-time computability, NP membership, phases on a grid, thresholds `c/(n+1)`,
few nonzero phases.
-/

open Finset LonelyNP LonelyNPRegime

namespace ShiftedHardness

variable {ν : ℕ}

/-- The shifts of the two-sided instance: the anchor is the lifted anchor `polShE` with `ε = 1/(8M²)`. -/
noncomputable def shShift2 (D : CNFData ν) (M : ℕ) : ℕ → ℝ :=
  sShift (polU M (bSet (cnfG D))) (polShE M (bSet (cnfG D)) (1 / (8 * (M : ℝ) ^ 2)))
    (cnfL D) (2 * M) cnfCC (cnfS D)

/-- The perturbed anchor alone: exact maximal loneliness `1/M + ε` (for `0 ≤ ε ≤ 1/(2M)`). -/
theorem polE_isML {M : ℕ} {B : Finset ℕ} (hB : Adm M B) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / (2 * (M : ℝ))) :
    IsMLS (polU M B) (polShE M B ε) (1 / (M : ℝ) + ε) := by
  refine ⟨⟨1 / (2 * (M : ℝ)), polShE_wit hB hε0 hε⟩, fun δ hδ => ?_⟩
  refine not_lonelyS_of_cover (fun t => ?_) hδ
  obtain ⟨u, hu, hd⟩ := pol_cover hB t
  refine ⟨u, hu, ?_⟩
  have h1 := dist1_add_le (t * u + polSh M B u) (polShE M B ε u - polSh M B u)
  rw [show t * u + polSh M B u + (polShE M B ε u - polSh M B u) = t * u + polShE M B ε u by ring]
    at h1
  have h2 := polShE_lip M B hε0 u
  linarith

/-- **Two-sided reduction correctness** (Route R plus Lemma L). -/
theorem cnf_shifted_two_sided (D : CNFData ν) {M : ℕ} (hH : CnfHyp D M) :
    (shInst D M).card + 1 = M ∧ (∀ v ∈ shInst D M, 0 < v) ∧
    (Sat D.Φ → IsMLS (shInst D M) (shShift2 D M) (1 / (M : ℝ) + 1 / (8 * (M : ℝ) ^ 2))) ∧
    (¬ Sat D.Φ → ¬ LonelyS (shInst D M) (shShift2 D M)
      (1 / (M : ℝ) - 1 / (8 * (M : ℝ) ^ 2))) := by
  obtain ⟨hc, hpos, -, -⟩ := cnf_shifted D hH
  have hB : Adm M (bSet (cnfG D)) := adm_bSet hH.h4 hH.hbig
  have hS := cnf_covSys D hH.hw M hH.hπM hH.hq hH.hdiv
  have hA := polAnchor hB
  have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hH.h4
  have hMpos : (0 : ℝ) < M := by linarith
  have h8 : (0 : ℝ) < 8 * (M : ℝ) ^ 2 := by positivity
  have hε0 : (0 : ℝ) ≤ 1 / (8 * (M : ℝ) ^ 2) := (one_div_pos.2 h8).le
  have hεpos : (0 : ℝ) < 1 / (8 * (M : ℝ) ^ 2) := one_div_pos.2 h8
  have hε1 : 1 / (8 * (M : ℝ) ^ 2) ≤ 1 / (2 * (M : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hQ' : ∀ y ∈ cnfS D, y.2 + 1 ≤ M := by
    intro y hy
    rcases cnfS_cases D hy with ⟨i, rfl⟩ | ⟨i, r, -, -, rfl⟩ | ⟨C, hC, rfl⟩
    · exact hH.hπM i
    · exact hH.hπM i
    · exact hH.hq C hC
  have hA2 : ShAnchor2 (polU M (bSet (cnfG D))) (polSh M (bSet (cnfG D)))
      (polShE M (bSet (cnfG D)) (1 / (8 * (M : ℝ) ^ 2))) M (2 * M)
      (1 / (8 * (M : ℝ) ^ 2)) (1 / (8 * (M : ℝ) ^ 2)) (1 / (4 * (M : ℝ) ^ 2)) 1 := by
    refine ⟨by have := hH.h4; omega, hA.hD, hε0, hεpos, ?_, hA.hηD, ?_, ?_,
      fun u _ => polShE_lip M _ hε0 u, hA.pin⟩
    · have e : 1 / (8 * (M : ℝ) ^ 2) + 1 / (8 * (M : ℝ) ^ 2) = 1 / (4 * (M : ℝ) ^ 2) := by
        field_simp; ring
      exact e.le
    · exact one_div_le_one_div_of_le (mul_pos hMpos (by linarith)) (by nlinarith)
    · intro u hu
      have e : (((1 : ℤ) : ℝ)) / ((2 * M : ℕ) : ℝ) = 1 / (2 * (M : ℝ)) := by push_cast; ring
      rw [e]
      exact polShE_wit hB hε0 hε1 u hu
  refine ⟨hc, hpos, ?_, ?_⟩
  · intro hsat
    exact s2_isMLS hA2 hS hQ' ((cnf_sat_iff D).1 hsat) (fun x => pol_cover hB x)
  · intro hns
    exact s2_no hA2 hS (cnf_unsat_cover D hns)

/-- The same with `n = |V|`: thresholds `1/(n+1) ± 1/(8(n+1)²)`. -/
theorem cnf_shifted_two_sided_card (D : CNFData ν) {M : ℕ} (hH : CnfHyp D M) :
    (Sat D.Φ → IsMLS (shInst D M) (shShift2 D M)
      (1 / (((shInst D M).card : ℝ) + 1) + 1 / (8 * (((shInst D M).card : ℝ) + 1) ^ 2))) ∧
    (¬ Sat D.Φ → ¬ LonelyS (shInst D M) (shShift2 D M)
      (1 / (((shInst D M).card : ℝ) + 1) - 1 / (8 * (((shInst D M).card : ℝ) + 1) ^ 2))) := by
  obtain ⟨hc, -, h1, h2⟩ := cnf_shifted_two_sided D hH
  have e : ((shInst D M).card : ℝ) + 1 = M := by exact_mod_cast hc
  rw [e]
  exact ⟨h1, h2⟩

/-- **Strict form:** the maximal loneliness exceeds `1/M` iff `Φ` is satisfiable. -/
theorem cnf_shifted_strict (D : CNFData ν) {M : ℕ} (hH : CnfHyp D M) :
    (∃ δ : ℝ, 1 / (M : ℝ) < δ ∧ LonelyS (shInst D M) (shShift2 D M) δ) ↔ Sat D.Φ := by
  obtain ⟨-, -, h1, h2⟩ := cnf_shifted_two_sided D hH
  have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hH.h4
  have h8 : (0 : ℝ) < 8 * (M : ℝ) ^ 2 := by positivity
  have hεpos : (0 : ℝ) < 1 / (8 * (M : ℝ) ^ 2) := one_div_pos.2 h8
  constructor
  · rintro ⟨δ, hδ, hl⟩
    by_contra hns
    exact h2 hns (hl.mono (by linarith))
  · intro hsat
    exact ⟨_, by linarith, (h1 hsat).1⟩

/-- **Non-strict form:** `1/M`-loneliness iff `Φ` is satisfiable. -/
theorem cnf_shifted_nonstrict (D : CNFData ν) {M : ℕ} (hH : CnfHyp D M) :
    LonelyS (shInst D M) (shShift2 D M) (1 / (M : ℝ)) ↔ Sat D.Φ := by
  obtain ⟨-, -, h1, h2⟩ := cnf_shifted_two_sided D hH
  have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hH.h4
  have h8 : (0 : ℝ) < 8 * (M : ℝ) ^ 2 := by positivity
  have hεpos : (0 : ℝ) < 1 / (8 * (M : ℝ) ^ 2) := one_div_pos.2 h8
  constructor
  · intro hl
    by_contra hns
    exact h2 hns (hl.mono (by linarith))
  · intro hsat
    exact ((h1 hsat).1).mono (by linarith)

/-- Existence of a parameter `M` (power of two) for the two-sided statement. -/
theorem cnf_shifted_two_sided_exists (D : CNFData ν) (hw : ∀ C ∈ D.Φ, 2 ≤ C.card) :
    ∃ M : ℕ, (shInst D M).card + 1 = M ∧
      (Sat D.Φ → IsMLS (shInst D M) (shShift2 D M) (1 / (M : ℝ) + 1 / (8 * (M : ℝ) ^ 2))) ∧
      (¬ Sat D.Φ → ¬ LonelyS (shInst D M) (shShift2 D M)
        (1 / (M : ℝ) - 1 / (8 * (M : ℝ) ^ 2))) := by
  obtain ⟨b, hb⟩ := exists_params D hw
  obtain ⟨h1, -, h2, h3⟩ := cnf_shifted_two_sided D hb
  exact ⟨2 ^ b, h1, h2, h3⟩

end ShiftedHardness

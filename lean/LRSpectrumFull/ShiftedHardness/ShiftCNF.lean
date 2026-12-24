import LRSpectrumFull.ShiftedHardness.ShiftPolCover
import LRSpectrumFull.ShiftedHardness.ShiftCNFSys

/-!
# Headline: the explicit shifted instance `V(Φ)` of a 3-CNF formula

Written and checked with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  A continuous-integration build of this file is pending (see the repository README).

For `D : CNFData ν` (clauses with at least two literals) and `M` satisfying `CnfHyp D M`, the
instance `shInst D M` with shifts `shShift D M` is defined WITHOUT reference to satisfiability:
it is Poliakova's configuration on the scale set `bSet G` (`G = cnfG D`, the number of distinct
gadget pairs `(Q, c)`), dilated by `L = ∏ π i`, together with one gadget speed `2M c L / Q` per class.

`cnf_shifted` proves, for every such `D`, `M`:
* `|V| + 1 = M` and all speeds are positive integers;
* `Sat Φ → IsMLS V s (1/M)` (the exact value `1/(|V|+1)`);
* `¬ Sat Φ → ¬ LonelyS V s (1/M - 1/(4M²))`.
Here `M = |V| + 1`, so these are the thresholds `1/(|V|+1)` and `1/(|V|+1) - 1/(4(|V|+1)²)`;
`cnf_shifted_card` restates this with `n = |V|`.

NOT formalised: that `Φ ↦ (V, s)` is computable in polynomial time, the bit length of the output, NP
membership of the shifted problem, NP-hardness of 3-SAT, and anything about complexity classes.
`CNFData.rC` is chosen by `Classical.choose`; the instance depends on it only modulo `qC`
(through `cnfCC`).  The shifts are real numbers in the Lean statement; they are rational
(`(1+1/M)/2`, `-1/M`, `1/4`, `-c ρ/Q` modulo `ℤ`).
-/

open Finset LonelyNP LonelyNPRegime

namespace ShiftedHardness

/-! ### The scale set -/

/-- `B = {6 i + 1 : i < G}`. -/
def bSet (G : ℕ) : Finset ℕ := (Finset.range G).image (fun i => 6 * i + 1)

lemma card_bSet (G : ℕ) : (bSet G).card = G := by
  unfold bSet
  rw [Finset.card_image_of_injective _ (fun a b h => by
    have : 6 * a + 1 = 6 * b + 1 := h
    omega), Finset.card_range]

lemma coprime_six (i : ℕ) : Nat.Coprime (6 * i + 1) 6 := by
  have h1 : Nat.gcd (6 * i + 1) 6 ∣ 6 := Nat.gcd_dvd_right _ _
  have h2 : Nat.gcd (6 * i + 1) 6 ∣ 6 * i + 1 := Nat.gcd_dvd_left _ _
  have h3 : Nat.gcd (6 * i + 1) 6 ∣ 6 * i := Dvd.dvd.mul_right h1 i
  have h4 : Nat.gcd (6 * i + 1) 6 ∣ 1 := (Nat.dvd_add_right h3).1 h2
  exact Nat.dvd_one.1 h4

lemma adm_bSet {M G : ℕ} (h4 : 4 ≤ M) (hbig : 576 * G + 3 ≤ M) : Adm M (bSet G) := by
  refine ⟨h4, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    omega
  · intro b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    exact coprime_six i
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
    have := Finset.mem_range.1 hi
    omega

/-! ### The anchor -/

/-- The Poliakova configuration is an anchor for Theorem S*: `N = M`, `D = 2M`, `a0 = 1`,
`η = 1/(4M²)`. -/
theorem polAnchor {M : ℕ} {B : Finset ℕ} (hB : Adm M B) :
    ShAnchor (polU M B) (polSh M B) M (2 * M) (1 / (4 * (M : ℝ) ^ 2)) 1 := by
  have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hB.hM
  have hMpos : (0 : ℝ) < M := by linarith
  have h4M2 : (0 : ℝ) < 4 * (M : ℝ) ^ 2 := mul_pos (by norm_num) (pow_pos hMpos 2)
  have hη : (0 : ℝ) < 1 / (4 * (M : ℝ) ^ 2) := one_div_pos.2 h4M2
  refine ⟨by have := hB.hM; omega, by have := hB.hM; omega, hη, ?_, ?_, ?_⟩
  · push_cast
    have e : (2 * (M : ℝ) + 1) * (1 / (4 * (M : ℝ) ^ 2)) = (2 * (M : ℝ) + 1) / (4 * (M : ℝ) ^ 2) := by
      ring
    rw [e, div_le_div_iff₀ h4M2 hMpos]
    nlinarith
  · intro u hu
    have e : (((1 : ℤ) : ℝ)) / ((2 * M : ℕ) : ℝ) = 1 / (2 * (M : ℝ)) := by push_cast; ring
    rw [e]
    exact pol_wit hB u hu
  · intro x h
    have hη1 : 2 * (1 / (4 * (M : ℝ) ^ 2)) < 1 / ((M : ℝ) * ((M : ℝ) + 1)) := by
      have e : 2 * (1 / (4 * (M : ℝ) ^ 2)) = 1 / (2 * (M : ℝ) ^ 2) := by
        have : (M : ℝ) ≠ 0 := hMpos.ne'
        first | (field_simp; ring) | field_simp
      rw [e]
      apply one_div_lt_one_div_of_lt (mul_pos hMpos (by linarith))
      nlinarith
    have h5 : 5 * (1 / (4 * (M : ℝ) ^ 2)) < 1 / (M : ℝ) := by
      have e : 5 * (1 / (4 * (M : ℝ) ^ 2)) = (5 / (4 * (M : ℝ))) * (1 / (M : ℝ)) := by
        have : (M : ℝ) ≠ 0 := hMpos.ne'
        first | (field_simp; ring) | field_simp
      rw [e]
      have h1 : 5 / (4 * (M : ℝ)) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      exact mul_lt_of_lt_one_left (one_div_pos.2 hMpos) h1
    obtain ⟨a, ha⟩ := pol_pin hB hη hη1 h5 h
    refine ⟨a, ?_⟩
    have e : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
    rw [e]
    exact ha

/-! ### The instance and the headline -/

variable {ν : ℕ}

/-- Hypotheses on the parameter `M` (`576 G + 3 ≤ M` is slightly stronger than
`96 (6G - 5) + 3 ≤ M`). -/
structure CnfHyp (D : CNFData ν) (M : ℕ) : Prop where
  hw : ∀ C ∈ D.Φ, 2 ≤ C.card
  hπM : ∀ i, D.π i + 1 ≤ M
  hq : ∀ C ∈ D.Φ, D.qC C + 1 ≤ M
  hdiv : ∀ i, ¬ D.π i ∣ M
  hbig : 576 * cnfG D + 3 ≤ M
  h4 : 4 ≤ M

/-- **The instance** `V(Φ)`: defined from `D` and `M` alone, no mention of satisfiability. -/
noncomputable def shInst (D : CNFData ν) (M : ℕ) : Finset ℕ :=
  sInst (polU M (bSet (cnfG D))) (cnfL D) (2 * M) cnfCC (cnfS D)

/-- The starting positions (shifts) of `shInst D M`. -/
noncomputable def shShift (D : CNFData ν) (M : ℕ) : ℕ → ℝ :=
  sShift (polU M (bSet (cnfG D))) (polSh M (bSet (cnfG D))) (cnfL D) (2 * M) cnfCC (cnfS D)

/-- **Reduction correctness for the shifted problem**. -/
theorem cnf_shifted (D : CNFData ν) {M : ℕ} (hH : CnfHyp D M) :
    (shInst D M).card + 1 = M ∧ (∀ v ∈ shInst D M, 0 < v) ∧
    (Sat D.Φ → IsMLS (shInst D M) (shShift D M) (1 / (M : ℝ))) ∧
    (¬ Sat D.Φ → ¬ LonelyS (shInst D M) (shShift D M)
      (1 / (M : ℝ) - 1 / (4 * (M : ℝ) ^ 2))) := by
  have hB : Adm M (bSet (cnfG D)) := adm_bSet hH.h4 hH.hbig
  have hS := cnf_covSys D hH.hw M hH.hπM hH.hq hH.hdiv
  have hA := polAnchor hB
  have hD1 : 1 ≤ 2 * M := by have := hH.h4; omega
  refine ⟨?_, sInst_pos hS hD1 (pol_pos hB), ?_, ?_⟩
  · have h1 := shS_card (U := polU M (bSet (cnfG D))) hS
    have h2 := pol_card hB
    have h3 : (gSpeeds (2 * M) (cnfL D) cnfCC (cnfS D)).card = cnfG D := card_gSpeeds hS hD1
    have h4 := card_bSet (cnfG D)
    have hb := hH.hbig
    unfold shInst
    rw [h1, h2, h3, h4]
    omega
  · intro hsat
    exact shS_isMLS hA hS ((cnf_sat_iff D).1 hsat) (fun x => pol_cover hB x)
  · intro hns
    exact shS_no hA hS (cnf_unsat_cover D hns)

/-- The same statement with `n = |V|` and thresholds `1/(n+1)` and `1/(n+1) - 1/(4(n+1)²)`. -/
theorem cnf_shifted_card (D : CNFData ν) {M : ℕ} (hH : CnfHyp D M) :
    (Sat D.Φ → IsMLS (shInst D M) (shShift D M) (1 / (((shInst D M).card : ℝ) + 1))) ∧
    (¬ Sat D.Φ → ¬ LonelyS (shInst D M) (shShift D M)
      (1 / (((shInst D M).card : ℝ) + 1) - 1 / (4 * (((shInst D M).card : ℝ) + 1) ^ 2))) := by
  obtain ⟨hc, -, h1, h2⟩ := cnf_shifted D hH
  have e : ((shInst D M).card : ℝ) + 1 = M := by exact_mod_cast hc
  rw [e]
  exact ⟨h1, h2⟩

end ShiftedHardness

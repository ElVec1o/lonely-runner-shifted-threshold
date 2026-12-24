import LRSpectrumFull.ShiftedHardness.ShiftCNF

/-!
# Existence of the parameter `M`

Written and checked with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  A continuous-integration build of this file is pending (see the repository README).

For every `D : CNFData ν` all of whose clauses have at least two literals there is a power of two
`M = 2^b` satisfying `CnfHyp D M` (so `gcd(M, L) = 1` because `L` is odd).  The bound is explicit:
`b = 576 G + 4 + Σ π i + Σ qC`.  Not formalised: the size of `M` as a function of the input length
(this is part of the polynomial-time packaging, listed as NOT formalised).
-/

open Finset LonelyNPRegime

namespace ShiftedHardness

variable {ν : ℕ}

theorem exists_params (D : CNFData ν) (hw : ∀ C ∈ D.Φ, 2 ≤ C.card) :
    ∃ b : ℕ, CnfHyp D (2 ^ b) := by
  refine ⟨576 * cnfG D + 4 + ∑ i, D.π i + ∑ C ∈ D.Φ, D.qC C + 1, ?_⟩
  set b := 576 * cnfG D + 4 + ∑ i, D.π i + ∑ C ∈ D.Φ, D.qC C + 1 with hb
  have hM : b < 2 ^ b := by
    first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self b | exact Nat.lt_two_pow b
  have hπ : ∀ i, D.π i ≤ ∑ j, D.π j := fun i =>
    Finset.single_le_sum (f := fun j => D.π j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hQ : ∀ C ∈ D.Φ, D.qC C ≤ ∑ C ∈ D.Φ, D.qC C := fun C hC =>
    Finset.single_le_sum (f := fun C => D.qC C) (fun j _ => Nat.zero_le _) hC
  have hdiv : ∀ i, ¬ D.π i ∣ 2 ^ b := by
    intro i hdvd
    have h2 : D.π i ∣ 2 := (D.hprime i).dvd_of_dvd_pow hdvd
    have := Nat.le_of_dvd (by norm_num) h2
    have := D.hge3 i
    omega
  generalize 2 ^ b = M at hM hdiv ⊢
  refine ⟨hw, fun i => ?_, fun C hC => ?_, hdiv, ?_, ?_⟩
  · have := hπ i; omega
  · have := hQ C hC; omega
  · omega
  · omega

/-- The headline for a suitable `M`: for every formula with clauses of at least two literals there
is a power of two `M` such that the explicit instance has `|V| + 1 = M` and the dichotomy holds. -/
theorem cnf_shifted_exists (D : CNFData ν) (hw : ∀ C ∈ D.Φ, 2 ≤ C.card) :
    ∃ M : ℕ, (shInst D M).card + 1 = M ∧
      (Sat D.Φ → IsMLS (shInst D M) (shShift D M) (1 / (M : ℝ))) ∧
      (¬ Sat D.Φ → ¬ LonelyS (shInst D M) (shShift D M)
        (1 / (M : ℝ) - 1 / (4 * (M : ℝ) ^ 2))) := by
  obtain ⟨b, hb⟩ := exists_params D hw
  obtain ⟨h1, -, h2, h3⟩ := cnf_shifted D hb
  exact ⟨2 ^ b, h1, h2, h3⟩

end ShiftedHardness

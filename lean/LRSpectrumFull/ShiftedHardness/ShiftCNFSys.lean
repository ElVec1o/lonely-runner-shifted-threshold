import LRSpectrumFull.LonelyNPPin
import LRSpectrumFull.ShiftedHardness.ShiftAnchorS

/-!
# The class system of a 3-CNF formula, as input to Theorem S*

Written and checked with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  A continuous-integration build of this file is pending (see the repository README).

For `D : CNFData ν` the classes are those of `LonelyNPPin.cnfSys D`: `(0, p_i)` for the primes,
`(r, p_i)` for `3 ≤ r ≤ p_i - 1`, and one class `(rC C, qC C)` per clause (reuse of the built
`LonelyNPRegime.CNFData` and `LonelyNPPin.cnfSys_iff`).  The multiplier is

  `cnfCC (ρ, Q) = 1` if `ρ = 0`, and `(ρ mod Q)` (as a natural number) otherwise,

so that `(Q, c)` determines `ρ` modulo `Q`.  The clash between a prime class
`(0, p)` (`c = 1`) and a clause class `(1, p)` is excluded by the hypothesis that every clause has at
least two literals (`hw : 2 ≤ C.card`).  Result: `cnf_covSys : CovSys M (2M) L S cc`
for `L = ∏ π i`, `S = cnfS D`, `cc = cnfCC`, under `π i + 1 ≤ M`, `qC C + 1 ≤ M`, `π i ∤ M`.
-/

open Finset LonelyNPRegime

namespace ShiftedHardness

section CNFSys

variable {ν : ℕ} (D : CNFData ν)

/-- The multiplier of a class. -/
noncomputable def cnfCC (y : ℤ × ℕ) : ℕ := if y.1 = 0 then 1 else (y.1 % (y.2 : ℤ)).toNat

/-- `L = ∏ π i`. -/
def cnfL : ℕ := ∏ i, D.π i

/-- The classes of the formula. -/
noncomputable def cnfS : Finset (ℤ × ℕ) := LonelyNPPin.cnfSys D

/-- The number of distinct gadget pairs `(Q, c)`. -/
noncomputable def cnfG : ℕ := ((cnfS D).image (fun y => (y.2, cnfCC y))).card

lemma cnfS_cases {y : ℤ × ℕ} (hy : y ∈ cnfS D) :
    (∃ i, y = ((0 : ℤ), D.π i)) ∨ (∃ (i : Fin ν) (r : ℕ), 3 ≤ r ∧ r ≤ D.π i - 1 ∧ y = ((r : ℤ), D.π i)) ∨
    (∃ C ∈ D.Φ, y = ((D.rC C : ℤ), D.qC C)) := by
  unfold cnfS LonelyNPPin.cnfSys at hy
  rcases Finset.mem_union.1 hy with h | h
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
    have hp' : p ∈ Finset.univ.image D.π := hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp'
    exact Or.inl ⟨i, rfl⟩
  · unfold CNFData.X at h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨i, -, h⟩ := Finset.mem_biUnion.1 h
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 h
      have hr' := Finset.mem_Icc.1 hr
      exact Or.inr (Or.inl ⟨i, r, hr'.1, hr'.2, rfl⟩)
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 h
      exact Or.inr (Or.inr ⟨C, hC, rfl⟩)

lemma rC_ne (C : Clause ν) (hC : C ∈ D.Φ) : (D.rC C : ℤ) ≠ 0 := by
  intro h
  have h0 : D.rC C = 0 := by exact_mod_cast h
  have hco := D.rC_coprime C hC
  rw [h0] at hco
  have := (Nat.coprime_zero_left _).1 hco
  have := D.qC_ge C hC
  omega

/-- Residues of units modulo `Q ≥ 2`. -/
lemma cc_emod (ρ : ℤ) (Q : ℕ) (hQ : 2 ≤ Q) (hcop : IsCoprime ρ (Q : ℤ)) :
    1 ≤ (ρ % (Q : ℤ)).toNat ∧ (ρ % (Q : ℤ)).toNat < Q ∧ Nat.Coprime (ρ % (Q : ℤ)).toNat Q ∧
      (((ρ % (Q : ℤ)).toNat : ℕ) : ℤ) = ρ % (Q : ℤ) := by
  have hQ0 : (0 : ℤ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have h0 : 0 ≤ ρ % (Q : ℤ) := Int.emod_nonneg _ hQ0.ne'
  have h1 : ρ % (Q : ℤ) < Q := Int.emod_lt_of_pos _ hQ0
  have hcast : (((ρ % (Q : ℤ)).toNat : ℕ) : ℤ) = ρ % (Q : ℤ) := Int.toNat_of_nonneg h0
  have hco : IsCoprime (ρ % (Q : ℤ)) (Q : ℤ) := by
    obtain ⟨a, b, hab⟩ := hcop
    refine ⟨a, b + a * (ρ / (Q : ℤ)), ?_⟩
    have e : ρ % (Q : ℤ) = ρ - (Q : ℤ) * (ρ / (Q : ℤ)) := Int.emod_def ρ Q
    linear_combination hab + a * e
  have hcop' : Nat.Coprime (ρ % (Q : ℤ)).toNat Q := by
    apply Nat.isCoprime_iff_coprime.1
    rw [hcast]; exact hco
  have hpos : 1 ≤ (ρ % (Q : ℤ)).toNat := by
    by_contra hlt
    have h00 : (ρ % (Q : ℤ)).toNat = 0 := Nat.lt_one_iff.1 (not_le.1 hlt)
    rw [h00] at hcop'
    have := (Nat.coprime_zero_left Q).1 hcop'
    omega
  have hlt : (ρ % (Q : ℤ)).toNat < Q := by
    have : (((ρ % (Q : ℤ)).toNat : ℕ) : ℤ) < (Q : ℤ) := by rw [hcast]; exact h1
    exact_mod_cast this
  exact ⟨hpos, hlt, hcop', hcast⟩

/-- Properties of the multipliers on the classes of the formula. -/
lemma cnfCC_spec {y : ℤ × ℕ} (hy : y ∈ cnfS D) :
    1 ≤ cnfCC y ∧ cnfCC y < y.2 ∧ Nat.Coprime (cnfCC y) y.2 ∧
      (y.1 ≠ 0 → ((cnfCC y : ℕ) : ℤ) = y.1 % (y.2 : ℤ)) ∧ (y.1 = 0 → cnfCC y = 1) := by
  have key : ∀ (ρ : ℤ) (Q : ℕ), (ρ, Q) = y → ρ ≠ 0 → 2 ≤ Q → IsCoprime ρ (Q : ℤ) →
      1 ≤ cnfCC y ∧ cnfCC y < y.2 ∧ Nat.Coprime (cnfCC y) y.2 ∧
      (y.1 ≠ 0 → ((cnfCC y : ℕ) : ℤ) = y.1 % (y.2 : ℤ)) ∧ (y.1 = 0 → cnfCC y = 1) := by
    intro ρ Q hyq hρ hQ hco
    subst hyq
    have hc : cnfCC (ρ, Q) = (ρ % (Q : ℤ)).toNat := by
      unfold cnfCC; exact if_neg hρ
    obtain ⟨a1, a2, a3, a4⟩ := cc_emod ρ Q hQ hco
    rw [hc]
    exact ⟨a1, a2, a3, fun _ => a4, fun h => (hρ h).elim⟩
  rcases cnfS_cases D hy with ⟨i, rfl⟩ | ⟨i, r, hr3, hrp, rfl⟩ | ⟨C, hC, rfl⟩
  · have hp3 := D.hge3 i
    have hc : cnfCC ((0 : ℤ), D.π i) = 1 := by unfold cnfCC; exact if_pos rfl
    rw [hc]
    exact ⟨le_rfl, (by show 1 < D.π i; omega), Nat.coprime_one_left _,
      fun h => (h rfl).elim, fun _ => rfl⟩
  · have hp3 := D.hge3 i
    have hcop : Nat.Coprime r (D.π i) := by
      apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd (D.hprime i)]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    exact key (r : ℤ) (D.π i) rfl (by exact_mod_cast (by omega : r ≠ 0)) (by omega)
      (Nat.isCoprime_iff_coprime.2 hcop)
  · exact key (D.rC C : ℤ) (D.qC C) rfl (rC_ne D C hC) (by have := D.qC_ge C hC; omega)
      (Nat.isCoprime_iff_coprime.2 (D.rC_coprime C hC))

/-- Classes with `ρ = 0` have a prime modulus. -/
lemma cnfS_zero_mod {y : ℤ × ℕ} (hy : y ∈ cnfS D) (h0 : y.1 = 0) : ∃ i, y.2 = D.π i := by
  rcases cnfS_cases D hy with ⟨i, rfl⟩ | ⟨i, r, hr3, hrp, rfl⟩ | ⟨C, hC, rfl⟩
  · exact ⟨i, rfl⟩
  · exfalso
    have : (r : ℤ) = 0 := h0
    have : r = 0 := by exact_mod_cast this
    omega
  · exact absurd h0 (rC_ne D C hC)

/-- A clause with at least two literals has a modulus that is not a prime of the system. -/
lemma clause_not_prime (hw : ∀ C ∈ D.Φ, 2 ≤ C.card) (C : Clause ν) (hC : C ∈ D.Φ) (i : Fin ν) :
    D.qC C ≠ D.π i := by
  intro h
  obtain ⟨l, hl, l', hl', hne⟩ := Finset.one_lt_card.1 (show 1 < C.card by have := hw C hC; omega)
  have d1 : D.π l.1 ∣ D.qC C := Finset.dvd_prod_of_mem (fun l : Fin ν × Bool => D.π l.1) hl
  have d2 : D.π l'.1 ∣ D.qC C := Finset.dvd_prod_of_mem (fun l : Fin ν × Bool => D.π l.1) hl'
  rw [h] at d1 d2
  have e1 := (Nat.prime_dvd_prime_iff_eq (D.hprime _) (D.hprime i)).1 d1
  have e2 := (Nat.prime_dvd_prime_iff_eq (D.hprime _) (D.hprime i)).1 d2
  exact hne (D.hdist C hC l hl l' hl' (D.hinj (e1.trans e2.symm)))

/-- A prime class `(0, p)` and a non-zero class cannot share `Q` and `c`. -/
lemma zero_clash (hw : ∀ C ∈ D.Φ, 2 ≤ C.card) {y y' : ℤ × ℕ} (hy : y ∈ cnfS D)
    (hy' : y' ∈ cnfS D) (h0 : y.1 = 0) (h0' : y'.1 ≠ 0) (hq : y.2 = y'.2)
    (hc : cnfCC y = cnfCC y') : False := by
  obtain ⟨i, hi⟩ := cnfS_zero_mod D hy h0
  have hc1 : cnfCC y = 1 := (cnfCC_spec D hy).2.2.2.2 h0
  have e := (cnfCC_spec D hy').2.2.2.1 h0'
  rw [← hc, hc1] at e
  rcases cnfS_cases D hy' with ⟨j, rfl⟩ | ⟨j, r, hr3, hrp, rfl⟩ | ⟨C, hC, rfl⟩
  · exact h0' rfl
  · have hp3 := D.hge3 j
    have hlt : (r : ℤ) < (D.π j : ℤ) := by exact_mod_cast (by omega : r < D.π j)
    dsimp only at e
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg r) hlt] at e
    have : (1 : ℤ) = r := by exact_mod_cast e
    omega
  · exact clause_not_prime D hw C hC i ((hq : y.2 = D.qC C).symm.trans hi)

lemma cnfS_cons (hw : ∀ C ∈ D.Φ, 2 ≤ C.card) :
    ∀ y ∈ cnfS D, ∀ y' ∈ cnfS D, y.2 = y'.2 → cnfCC y = cnfCC y' →
      y.1 ≡ y'.1 [ZMOD (y.2 : ℤ)] := by
  intro y hy y' hy' hq hc
  by_cases h0 : y.1 = 0
  · by_cases h0' : y'.1 = 0
    · show y.1 % (y.2 : ℤ) = y'.1 % (y.2 : ℤ)
      rw [h0, h0']
    · exact (zero_clash D hw hy hy' h0 h0' hq hc).elim
  · by_cases h0' : y'.1 = 0
    · exact (zero_clash D hw hy' hy h0' h0 hq.symm hc.symm).elim
    · have e1 := (cnfCC_spec D hy).2.2.2.1 h0
      have e2 := (cnfCC_spec D hy').2.2.2.1 h0'
      show y.1 % (y.2 : ℤ) = y'.1 % (y.2 : ℤ)
      rw [← e1, hq, ← e2, hc]

/-- The system of a formula is a `CovSys` for `N = M`, `D = 2M`, `L = ∏ π i`. -/
theorem cnf_covSys (hw : ∀ C ∈ D.Φ, 2 ≤ C.card) (M : ℕ) (hπM : ∀ i, D.π i + 1 ≤ M)
    (hq : ∀ C ∈ D.Φ, D.qC C + 1 ≤ M) (hπdiv : ∀ i, ¬ D.π i ∣ M) :
    CovSys M (2 * M) (cnfL D) (cnfS D) cnfCC := by
  have hLpos : 0 < cnfL D := Finset.prod_pos (fun i _ => (D.hprime i).pos)
  have hc2 : Nat.Coprime 2 (cnfL D) :=
    Nat.Coprime.prod_right (fun i _ =>
      (Nat.coprime_primes Nat.prime_two (D.hprime i)).2 (by have := D.hge3 i; omega))
  have hcM : Nat.Coprime M (cnfL D) :=
    Nat.Coprime.prod_right (fun i _ =>
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (D.hprime i)).2 (hπdiv i)))
  refine ⟨hLpos, Nat.Coprime.mul hc2 hcM, ?_, ?_, cnfS_cons D hw⟩
  · intro y hy
    have hm := LonelyNPPin.cnfSys_mod D y hy
    refine ⟨by have := hm.1; omega, ?_, hm.2⟩
    rcases cnfS_cases D hy with ⟨i, rfl⟩ | ⟨i, r, -, -, rfl⟩ | ⟨C, hC, rfl⟩
    · have := hπM i; show D.π i ≤ M; omega
    · have := hπM i; show D.π i ≤ M; omega
    · have := hq C hC; show D.qC C ≤ M; omega
  · intro y hy
    exact ⟨(cnfCC_spec D hy).1, (cnfCC_spec D hy).2.1, (cnfCC_spec D hy).2.2.1⟩

/-- Satisfiability is solvability of the system of classes. -/
theorem cnf_sat_iff : Sat D.Φ ↔ ∃ x : ℤ, ∀ y ∈ cnfS D, ¬ x ≡ y.1 [ZMOD (y.2 : ℤ)] :=
  (CNFData.sat_iff_solves D).trans (LonelyNPPin.cnfSys_iff D).symm

/-- Unsatisfiability is covering. -/
theorem cnf_unsat_cover (h : ¬ Sat D.Φ) : ∀ x : ℤ, ∃ y ∈ cnfS D, x ≡ y.1 [ZMOD (y.2 : ℤ)] := by
  intro x
  by_contra hcon
  push_neg at hcon
  exact h ((cnf_sat_iff D).2 ⟨x, hcon⟩)

end CNFSys

end ShiftedHardness

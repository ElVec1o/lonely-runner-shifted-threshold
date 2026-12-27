/-
# S1, semantic form, for an arbitrary reduced 3-CNF, with the size link.   STATUS: written, NOT compiled.

Seat LEAN_FIX1, 2026-12-27 (task 4).

Input: `Φ : Finset (Clause ν)` with clauses of 2 or 3 literals on distinct variables (the output shape of
`ShiftedNP.sat3_polyRed_sat3N`; the list-formula version is `s1_semantic_normalised_list`).

`sizeBound ν m = (ν+1) + (ν+1) * pMax ν + 2 m`  with `pMax ν = 2 (ν+37) (2 size(ν+36) + 1)`.

* `mkCNF_cnfS_le`       `|cnfS (mkCNF Φ)| <= sizeBound ν |Φ|`   (the SIZE LINK; uses the existing `card_cnfS_le`).
* `sizeBound_le`        `sizeBound ν m <= 5 (ν+37)^3 + 2 m`.   HONEST BOUND: the cubic comes from `(ν+1)` classes-per-prime
                        times `pMax ν = O(ν log ν)` times the `(ν+1)` primes in `Sigma pi_i`, then crudely `size n <= n`;
                        the sharper form is `(ν+1) + (ν+1) pMax ν + 2m = O(ν^2 log ν + m)`.  It is polynomial, not linear.
* `s1_semantic_normalised`   for every `C >= sizeBound ν |Φ| + 2` there is `R` with
                        `GapWitness (1/32) (1/(32 C)) (Sat Φ) (11265 C (log2 C + 1)) R`.
                        So the gap factor is `C = Theta(poly(ν, |Φ|))`, i.e. it GROWS with the formula (as in
                        `s1_gap_corollary`); this is NOT a constant-factor gap.

Existence statement only (same classical triviality as `s1_semantic`; FIDELITY_G1S1 section 1.8): no computability.
-/
import Mathlib
import LRSpectrumFull.ShiftedGap.Unconditional
import LRSpectrumFull.ShiftedGap.NormCNF
import LRSpectrumFull.ShiftedGap.Bridge

open Finset LonelyNP LonelyNPRegime

namespace ShiftedGap

open ShiftedHardness

/-- The size bound for the number of classes. -/
def sizeBound (ν m : ℕ) : ℕ := (ν + 1) + (ν + 1) * pMax ν + 2 * m

theorem mkCNF_cnfS_le {ν : ℕ} (Φ : Finset (Clause ν)) (hc : ∀ cl ∈ Φ, cl.card = 2 ∨ cl.card = 3)
    (hd : ∀ cl ∈ Φ, ∀ l ∈ cl, ∀ l' ∈ cl, l.1 = l'.1 → l = l') :
    (cnfS (mkCNF Φ hc hd)).card ≤ sizeBound ν Φ.card := by
  have h := card_cnfS_le (mkCNF Φ hc hd) (pMax ν) (mkCNF_pi_le Φ hc hd)
  have h2 := mkCNF_card_le Φ hc hd
  unfold sizeBound
  omega

lemma sizeBound_le (ν m : ℕ) : sizeBound ν m ≤ 5 * (ν + 37) ^ 3 + 2 * m := by
  unfold sizeBound
  have h1 := pMax_le ν
  have h2 : (ν + 1) * pMax ν ≤ (ν + 1) * (4 * (ν + 37) ^ 2) := Nat.mul_le_mul_left _ h1
  have h3 : (ν + 1) * (4 * (ν + 37) ^ 2) ≤ (ν + 37) * (4 * (ν + 37) ^ 2) :=
    Nat.mul_le_mul_right _ (by omega)
  have h4 : ν + 1 ≤ (ν + 37) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  have h5 : (ν + 37) * (4 * (ν + 37) ^ 2) = 4 * (ν + 37) ^ 3 := by ring
  omega

lemma gapWitness_congr {dY dN : ℝ} {P Q : Prop} {n : ℕ} {R : Finset (ℕ × ℝ)} (e : P ↔ Q)
    (W : GapWitness dY dN P n R) : GapWitness dY dN Q n R :=
  ⟨W.wf, W.card_le, fun h => W.yes (e.2 h), fun h => W.no (fun h' => h (e.1 h'))⟩

/-- **S1, semantic form, for an arbitrary reduced 3-CNF** (clauses of 2 or 3 literals, distinct variables):
there is a `CNFData (ν+1)` with primes `>= 37` and exactly-three-literal clauses, equisatisfiable with `Φ`,
with `|cnfS D| <= sizeBound ν |Φ|`, and for every `C >= sizeBound ν |Φ| + 2` a runner set `R`
with `GapWitness (1/32) (1/(32 C)) (Sat Φ) (11265 C (log2 C + 1)) R`. -/
theorem s1_semantic_normalised {ν : ℕ} (Φ : Finset (Clause ν))
    (hc : ∀ cl ∈ Φ, cl.card = 2 ∨ cl.card = 3)
    (hd : ∀ cl ∈ Φ, ∀ l ∈ cl, ∀ l' ∈ cl, l.1 = l'.1 → l = l') :
    ∃ D : CNFData (ν + 1), (∀ i, 37 ≤ D.π i) ∧ (∀ C ∈ D.Φ, C.card = 3) ∧
      (Sat D.Φ ↔ Sat Φ) ∧ (cnfS D).card ≤ sizeBound ν Φ.card ∧
      ∀ C : ℕ, sizeBound ν Φ.card + 2 ≤ C →
        ∃ R : Finset (ℕ × ℝ),
          GapWitness (1 / 32) (1 / (32 * (C : ℝ))) (Sat Φ) (11265 * C * (Nat.log 2 C + 1)) R := by
  refine ⟨mkCNF Φ hc hd, mkCNF_hp Φ hc hd, mkCNF_hw Φ hc hd, mkCNF_sat Φ hc hd,
    mkCNF_cnfS_le Φ hc hd, ?_⟩
  intro C hC
  have hC2 : 2 ≤ C := by omega
  have hcard : (cnfS (mkCNF Φ hc hd)).card ≤ C := (mkCNF_cnfS_le Φ hc hd).trans (by omega)
  obtain ⟨R, W⟩ := s1_gap_corollary (mkCNF Φ hc hd) (mkCNF_hp Φ hc hd) (mkCNF_hw Φ hc hd) C hC2 hcard
  exact ⟨R, gapWitness_congr (mkCNF_sat Φ hc hd) W⟩

/-- The same for a list formula of shape `ShiftedNP.ShapeOK` (clauses of 2 or 3 literals on distinct variables,
arbitrary natural variable names), with satisfiability `ShiftedNP.SatL`.  With `ShiftedNP.sat3_polyRed_sat3N`
this covers every 3-CNF (the passage is a `PTime` map there, not here). -/
theorem s1_semantic_normalised_list (φ : List (List (ℕ × Bool))) (h : ShiftedNP.ShapeOK φ) :
    ∃ (ν : ℕ) (m : ℕ), ∀ C : ℕ, sizeBound ν m + 2 ≤ C →
      ∃ R : Finset (ℕ × ℝ),
        GapWitness (1 / 32) (1 / (32 * (C : ℝ))) (ShiftedNP.SatL φ) (11265 * C * (Nat.log 2 C + 1)) R := by
  obtain ⟨ν, Φ, hc, hd, hsat⟩ := sat3N_to_finset φ h
  obtain ⟨D, -, -, -, -, hmain⟩ := s1_semantic_normalised Φ hc hd
  refine ⟨ν, Φ.card, fun C hC => ?_⟩
  obtain ⟨R, W⟩ := hmain C hC
  exact ⟨R, gapWitness_congr hsat W⟩

end ShiftedGap

#print axioms ShiftedGap.s1_semantic_normalised
#print axioms ShiftedGap.s1_semantic_normalised_list

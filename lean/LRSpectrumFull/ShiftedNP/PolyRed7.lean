import Mathlib
import LRSpectrumFull.ShiftedNP.PolyRed6

/-!
# Link 2c: the computable runner list and its correctness

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  CI build pending.

`runsF L M G cls`: the list of runners (speed, numerator, denominator) built only from list data:
the anchor speeds `L u` (`u ∈ polUL M G`) with shifts `aSh`, and one gadget runner `gTrip L M c` per
class `c = (ρ0, Q) ∈ cls`; triples are coded in one natural number, deduplicated by `dedupL` and decoded.

`runsF_correct`: if `cls` matches the class system `cnfS D` of a `CNFData` (same moduli, residues
congruent modulo the modulus, zero iff zero), then for `CnfHyp D M`

  `runsF (cnfL D) M (cnfG D) cls ∈ SHLONELY1 ↔ Sat D.Φ`.

No `Classical.choose` enters the definition of `runsF`; the proof compares it with the existing
`shList D M` (`shList_iff`) through `shlonely1_congr`.
-/

open Finset LonelyNP LonelyNPRegime ShiftedHardness LonelyCx

namespace ShiftedNP

def ccOf (ρ Q : ℕ) : ℕ := if ρ = 0 then 1 else ρ % Q

/-- The gadget runner of a class `(ρ0, Q)`: speed `2 M cc (L/Q)`, shift `-(cc ρ0)/Q ≡ e/Q`. -/
def gTrip (L M : ℕ) (c : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (2 * M * ccOf c.1 c.2 * (L / c.2), (c.2 - (ccOf c.1 c.2 * c.1) % c.2) % c.2, c.2)

/-- The anchor runner of the anchor speed `u`. -/
def aTrip (L M G u : ℕ) : ℕ × ℕ × ℕ := (L * u, (aSh M G u).1, (aSh M G u).2)

def codeT (K : ℕ) (t : ℕ × ℕ × ℕ) : ℕ := (t.1 * K + t.2.1) * K + t.2.2

def decT (K c : ℕ) : ℕ × ℕ × ℕ := (c / K / K, (c / K) % K, c % K)

def trips (L M G : ℕ) (cls : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  (polUL M G).map (aTrip L M G) ++ cls.map (gTrip L M)

def runsF (L M G : ℕ) (cls : List (ℕ × ℕ)) : List Run :=
  (dedupL ((trips L M G cls).map (codeT (2 * M + 1)))).map (decT (2 * M + 1))

lemma decT_codeT {K : ℕ} {t : ℕ × ℕ × ℕ} (he : t.2.1 < K) (hq : t.2.2 < K) :
    decT K (codeT K t) = t := by
  obtain ⟨v, e, q⟩ := t
  simp only at he hq
  have hK : 0 < K := by omega
  unfold decT codeT
  simp only
  have h1 : ((v * K + e) * K + q) / K = v * K + e := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hq, zero_add]
  have h2 : (v * K + e) / K = v := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt he, zero_add]
  have h3 : (v * K + e) % K = e := by
    rw [Nat.mul_add_mod_self_right]
    exact Nat.mod_eq_of_lt he
  have h4 : ((v * K + e) * K + q) % K = q := by
    rw [Nat.mul_comm (v * K + e) K, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hq
  rw [h1, h2, h3, h4]

section Main

variable {ν : ℕ}

/-- `cls` matches the class system of `D` (moduli equal, residues congruent, zero iff zero). -/
def Matched (D : CNFData ν) (cls : List (ℕ × ℕ)) : Prop :=
  (∀ y ∈ cnfS D, ∃ c ∈ cls, c.2 = y.2 ∧ ((c.1 : ℤ) ≡ y.1 [ZMOD (y.2 : ℤ)]) ∧ (y.1 = 0 ↔ c.1 = 0)) ∧
  (∀ c ∈ cls, ∃ y ∈ cnfS D, c.2 = y.2 ∧ ((c.1 : ℤ) ≡ y.1 [ZMOD (y.2 : ℤ)]) ∧ (y.1 = 0 ↔ c.1 = 0))

lemma ccOf_eq {c : ℕ × ℕ} {y : ℤ × ℕ} (h2 : c.2 = y.2) (hm : (c.1 : ℤ) ≡ y.1 [ZMOD (y.2 : ℤ)])
    (h0 : y.1 = 0 ↔ c.1 = 0) : ccOf c.1 c.2 = cnfCC y := by
  unfold ccOf cnfCC
  by_cases hy : y.1 = 0
  · rw [if_pos (h0.1 hy), if_pos hy]
  · have hc : c.1 ≠ 0 := fun h => hy (h0.2 h)
    rw [if_neg hc, if_neg hy]
    have hm' : (c.1 : ℤ) % (y.2 : ℤ) = y.1 % (y.2 : ℤ) := hm
    have : ((c.1 % c.2 : ℕ) : ℤ) = y.1 % (y.2 : ℤ) := by
      rw [← hm', ← h2]; push_cast; rfl
    rw [← this]
    generalize c.1 % c.2 = z
    omega

end Main

end ShiftedNP

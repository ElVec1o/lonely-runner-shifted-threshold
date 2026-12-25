import LRSpectrumFull.ShiftedNP.PolyRed2
import LRSpectrumFull.ShiftedNP.PolyRed3

/-!
# Summary: what is and is not proved towards NP-hardness of `SHLONELY1`

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  A continuous-integration build of this file is pending (see the repository README).

PROVED (standard axioms):
* `sat3_polyRed_sat3N : PolyRed SAT3 SAT3N` (PTime many-one reduction from 3-SAT to normalised 3-SAT);
* `sat3_to_shlonely1_setlevel`: for every 3-SAT formula `φ` there are `ν`, `D : CNFData ν` (all clauses of width at
  least 2, `Sat D.Φ ↔` satisfiability of the normalisation of `φ`) and `M` with `(shList D M).length + 1 = M` and
  `φ ∈ SAT3 ↔ shList D M ∈ SHLONELY1`.  This is a statement about EXISTENCE of the instance: the map
  `φ ↦ shList D M` is NOT shown to be `PTime` (nor computable), so it is NOT a `PolyRed`.

NOT proved: `PTime` of `φ ↦ shList (cnfOf (normAll φ)) M` (computable primes, CRT residues, covering system,
Poliakova list, `M = 2^b`, bit-size bound); `TCSP → 3-SAT` (hence NPtm-hardness of `SAT3`).
-/

namespace ShiftedNP

open LonelyCx LonelyNPRegime

theorem sat3_to_shlonely1_setlevel (φ : List (List Lit)) :
    ∃ (ν : ℕ) (D : CNFData ν) (M : ℕ), (∀ C ∈ D.Φ, 2 ≤ C.card) ∧ (SatL (normAll φ) ↔ Sat D.Φ) ∧
      (shList D M).length + 1 = M ∧ (φ ∈ SAT3 ↔ shList D M ∈ SHLONELY1) := by
  obtain ⟨ν, D, hw, hiff⟩ := shapeOK_to_cnf _ (normAll_shape φ)
  obtain ⟨M, hM1, hM2⟩ := shifted_np_summary.2 ν D hw
  refine ⟨ν, D, M, hw, hiff, hM1, ?_⟩
  have h1 : normAll φ ∈ SAT3N ↔ SatL (normAll φ) :=
    (sat3N_iff _).trans ⟨fun h => h.2, fun h => ⟨normAll_shape φ, h⟩⟩
  exact (sat3_iff_sat3N φ).trans (h1.trans (hiff.trans hM2))

end ShiftedNP

open ShiftedNP in
#print axioms sat3_polyRed_sat3N
open ShiftedNP in
#print axioms sat3_to_shlonely1_setlevel
open ShiftedNP in
#print axioms shapeOK_to_cnf
open ShiftedNP in
#print axioms normAll_shape

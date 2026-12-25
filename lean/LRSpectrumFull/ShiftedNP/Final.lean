import LRSpectrumFull.ShiftedNP.Member
import LRSpectrumFull.ShiftedNP.Bridge

/-!
# Summary theorems for the shifted lonely runner problem at the threshold `1/(n+1)`

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  A continuous-integration build of this file is pending (see the repository README).

* `shifted_np_summary`:
  (1) `NPtm SHLONELY1`: the problem "does the list of `n` rational-shift runners have a `1/(n+1)`-lonely time?"
      is in NP for Mathlib multi-stack machines (`CLDefs.NPtm`), with a `TM2ComputableInPolyTime` verifier;
  (2) for every Route R formula `D` (clauses of width at least 2) there is a power of two `M` such that the
      explicitly defined list `shList D M` has `M - 1` runners and `Sat D.Φ ↔ shList D M ∈ SHLONELY1`.
* `shlonely_extends_lonely`: the shifted problem extends the unshifted `LONELY` (all shifts zero).

NOT formalised: that `D ↦ shList D M` is a `PTime` map (it uses `Classical.choose`), the normalisation of
`SAT3` to `CNFData` form, `TCSP → 3-SAT` (3-SAT NP-hardness), hence NO `PolyRed` hardness statement.
-/

open LonelyCx LonelyNP LonelyNPRegime ShiftedHardness

namespace ShiftedNP

theorem shifted_np_summary :
    NPtm SHLONELY1 ∧
    ∀ (ν : ℕ) (D : CNFData ν), (∀ C ∈ D.Φ, 2 ≤ C.card) →
      ∃ M : ℕ, (shList D M).length + 1 = M ∧ (Sat D.Φ ↔ shList D M ∈ SHLONELY1) := by
  refine ⟨shlonely1_npTm, fun ν D hw => ?_⟩
  obtain ⟨b, hb⟩ := exists_params D hw
  exact ⟨2 ^ b, shList_iff D hb⟩

/-- Embedding of an unshifted instance. -/
def unshift (x : LInst) : SInst := (x.1.map fun v => (v, 0, 1), x.2.1, x.2.2)

theorem shlonely_extends_lonely (x : LInst) : unshift x ∈ SHLONELY ↔ x ∈ LONELY := by
  obtain ⟨V, p, q⟩ := x
  have hs : ∀ (r : Run), r ∈ V.map (fun v => ((v, 0, 1) : Run)) → shiftOf r = 0 := by
    intro r hr
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hr
    simp [shiftOf]
  have hwf : WFR (V.map fun v => ((v, 0, 1) : Run)) ↔ WFV V := by
    unfold WFR WFV
    simp only [List.map_map, List.mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa [Function.comp_def] using h1,
        fun v hv => (h2 _ ⟨v, hv, rfl⟩).1⟩
    · rintro ⟨h1, h2⟩
      refine ⟨by simpa [Function.comp_def] using h1, ?_⟩
      rintro r ⟨v, hv, rfl⟩
      exact ⟨h2 v hv, by norm_num⟩
  have hl : SLonely (V.map fun v => ((v, 0, 1) : Run)) ((p : ℝ) / q) ↔
      Lonely V.toFinset ((p : ℝ) / q) := by
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t, fun v hv => ?_⟩
      have := ht (v, 0, 1) (List.mem_map.2 ⟨v, by simpa using hv, rfl⟩)
      simpa [shiftOf] using this
    · rintro ⟨t, ht⟩
      refine ⟨t, fun r hr => ?_⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
      simpa [shiftOf] using ht v (by simpa using hv)
  show (WFR (V.map fun v => ((v, 0, 1) : Run)) ∧ 0 < q ∧
      SLonely (V.map fun v => ((v, 0, 1) : Run)) ((p : ℝ) / q)) ↔
    (WFV V ∧ 0 < q ∧ Lonely V.toFinset ((p : ℝ) / q))
  rw [hwf, hl]

end ShiftedNP

open ShiftedNP in
#print axioms shifted_np_summary
open ShiftedNP in
#print axioms shlonely_extends_lonely
open ShiftedNP in
#print axioms shlonely_npTm
open ShiftedNP in
#print axioms shList_iff
open ShiftedNP in
#print axioms checkS_sound
open ShiftedNP in
#print axioms checkS_complete
open ShiftedNP in
#print axioms s_endpoint

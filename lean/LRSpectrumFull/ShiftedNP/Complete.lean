/-
# Shifted Lonely Runner problem at threshold 1/(n+1): NP-complete relative to `NPtm`

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  CI build pending.

* `shlonely1_npTm_hard : NPtmHard SHLONELY1` from `sat3_npTm_hard` (CookSAT/Hard) and `polyRed_sat3_shlonely1` (PolyRed15).
* `shlonely1_np_complete : NPtm SHLONELY1 ∧ ∀ α [Enc α] [SerPT α] L, NPtm L → PolyRed L SHLONELY1`, the shape of `lonely_np_complete`.
* `shlonely1_np_complete_tm`: the machine form (`TM2ComputableInPolyTime`, finite stack alphabets), mirroring `lonely_np_complete_tm`.

LIMITS (same as `NPComplete.lean`): NP is relative to Mathlib multi-stack machines with finite alphabets (`NPtm`); reductions are
non-uniform in the machine; tree serialisation over four letters; `SerPT` hypothesis on the source type; no single-tape simulation;
`PolyRed` is the archive's `PTime` function algebra (machine form via `polyRed_machine`). The strict and two-sided promise variants
are not treated here.
-/
import LRSpectrumFull.ShiftedNP.PolyRed15
import LRSpectrumFull.ShiftedNP.Member
import LRSpectrumFull.CookSAT.Hard

namespace ShiftedNP

open LonelyCx LonelyNP Turing LonelyCx.TM2P LonelyCx.TM2Q LonelyCx.TM2T LonelyCx.TM2U LonelyCx.BSM

/-- `SHLONELY1` is `NPtm`-hard. -/
theorem shlonely1_npTm_hard : NPtmHard SHLONELY1 :=
  sat3_npTm_hard.of_polyRed polyRed_sat3_shlonely1

/-- **SHLONELY1 is NP-complete** (relative to `NPtm`). -/
theorem shlonely1_np_complete : NPtm SHLONELY1 ∧ NPtmHard SHLONELY1 :=
  ⟨shlonely1_npTm, shlonely1_npTm_hard⟩

/-- Spelled out, as in `lonely_np_complete`. -/
theorem shlonely1_np_complete' : NPtm SHLONELY1 ∧
    ∀ (α : Type) [Enc α] [SerPT α] (L : Set α), NPtm L → PolyRed L SHLONELY1 :=
  shlonely1_np_complete

/-- Machine form. -/
theorem shlonely1_np_complete_tm : NPtm SHLONELY1 ∧
    ∀ (α : Type) [Enc α] [SerPT α] (L : Set α), NPtm L →
      ∃ f : α → List Run, (∀ a, a ∈ L ↔ f a ∈ SHLONELY1) ∧
        ∃ T : TM2ComputableInPolyTime (fun a => ser (enc a)) (fun b => ser (enc b)) f,
          ∀ k, Finite (T.tm.Γ k) :=
  ⟨shlonely1_npTm, fun α _ _ L h => polyRed_machine (shlonely1_npTm_hard α L h)⟩

end ShiftedNP

open ShiftedNP in
#print axioms shlonely1_npTm_hard
open ShiftedNP in
#print axioms shlonely1_np_complete
open ShiftedNP in
#print axioms shlonely1_np_complete_tm

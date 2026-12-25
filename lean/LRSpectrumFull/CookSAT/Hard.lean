/-
# Cook-Levin side, step 3: 3-SAT is NPtm-hard

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  A continuous-integration build of this file is pending (see the repository README).

* `exact1_polyRed_sat3 : PolyRed EXACT1 SAT3`  (`ExactSat`, `ExactSatPT`).
* `tcsp_polyRed_sat3 : PolyRed TCSP SAT3` by `tcsp_polyRed_exact1` and transitivity (the TCSP to SAT3 direction that the archive lacked).
* `NPtmHard B`: the archive's notion (as in `npTm_polyRed_*`): every `NPtm` language over a `SerPT`-encoded type reduces to `B` by a
  many-one reduction in `PTime` (`PolyRed`).
* `sat3_npTm_hard : NPtmHard SAT3`, with `npTm_le_tcsp` (the Cook-Levin tableau of `NPComplete.lean`).

Limits (inherited from `NPComplete.lean`): NP means `NPtm` (Mathlib multi-stack machines with finite alphabets, tree serialisation over four letters);
`SAT3` is the archive's 3-SAT (clauses of at most three literals, `Lit = ℕ × Bool`); the reductions are non-uniform in the machine.
Membership of SAT3 in `NPtm` is not claimed here.
-/
import LRSpectrumFull.CookSAT.ExactSatPT
import LRSpectrumFull.NPComplete

namespace LonelyCx

open LonelyNP

theorem exact1_polyRed_sat3 : PolyRed EXACT1 SAT3 :=
  ⟨exactToSat, ptime_exactToSat, exact1_iff_sat3⟩

theorem tcsp_polyRed_sat3 : PolyRed TCSP SAT3 :=
  tcsp_polyRed_exact1.trans exact1_polyRed_sat3

/-- NPtm-hardness: every `NPtm` language over a `SerPT` type reduces to `B` in `PTime`. -/
def NPtmHard {β : Type} [Enc β] (B : Set β) : Prop :=
  ∀ (α : Type) [Enc α] [SerPT α] (L : Set α), NPtm L → PolyRed L B

theorem NPtmHard.of_polyRed {β γ : Type} [Enc β] [Enc γ] {B : Set β} {C : Set γ}
    (hB : NPtmHard B) (h : PolyRed B C) : NPtmHard C :=
  fun α _ _ L hL => (hB α L hL).trans h

theorem tcsp_npTm_hard : NPtmHard TCSP :=
  fun _ _ _ _ hL => npTm_le_tcsp hL

/-- **3-SAT is NPtm-hard** (Cook-Levin to 3-SAT, for Mathlib multi-stack machines). -/
theorem sat3_npTm_hard : NPtmHard SAT3 :=
  tcsp_npTm_hard.of_polyRed tcsp_polyRed_sat3

/-- Spelled out. -/
theorem npTm_polyRed_sat3 {α : Type} [Enc α] [SerPT α] {L : Set α} (h : NPtm L) : PolyRed L SAT3 :=
  sat3_npTm_hard α L h

end LonelyCx

#print axioms LonelyCx.exact1_iff_sat3
#print axioms LonelyCx.ptime_exactToSat
#print axioms LonelyCx.tcsp_polyRed_sat3
#print axioms LonelyCx.sat3_npTm_hard
#print axioms LonelyCx.npTm_polyRed_sat3

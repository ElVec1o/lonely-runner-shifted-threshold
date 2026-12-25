import Mathlib
import LRSpectrumFull.ShiftedNP.PolyRed12

/-!
# Link 3b: `PTime` of `runsF`

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  CI build pending.

Generic in the input type: if `L, M, G, cls` are `PTime` functions of the input and `M`, `G` have
polynomially bounded values, then `fun a => runsF (L a) (M a) (G a) (cls a)` is `PTime`.
-/

open Finset LonelyNP LonelyNPRegime ShiftedHardness LonelyCx
open LonelyCxGap hiding Lit Form SatL

namespace ShiftedNP

section PTB

variable {α : Type} [Enc α]

theorem ptime_ccOf {ρ Q : α → ℕ} (hρ : PTime ρ) (hQ : PTime Q) :
    PTime fun a => ccOf (ρ a) (Q a) :=
  (PTime.ite' (hρ.beq' (PTime.const' 0)) (PTime.const' 1) (hρ.mod' hQ)).of_eq fun a => by
    unfold ccOf; simp

theorem ptime_gTrip {L M : α → ℕ} {c : α → ℕ × ℕ} (hL : PTime L) (hM : PTime M) (hc : PTime c) :
    PTime fun a => gTrip (L a) (M a) (c a) := by
  have hρ : PTime fun a => (c a).1 := PTime.fst'.comp' hc
  have hQ : PTime fun a => (c a).2 := PTime.snd'.comp' hc
  have hcc := ptime_ccOf hρ hQ
  have hsp : PTime fun a => 2 * M a * ccOf (c a).1 (c a).2 * (L a / (c a).2) :=
    ((((PTime.const' 2).mul' hM).mul' hcc)).mul' (hL.div' hQ)
  have he : PTime fun a => ((c a).2 - (ccOf (c a).1 (c a).2 * (c a).1) % (c a).2) % (c a).2 :=
    (hQ.sub' ((hcc.mul' hρ).mod' hQ)).mod' hQ
  exact (hsp.pair' (he.pair' hQ)).of_eq fun a => rfl

theorem ptime_trips {L M G : α → ℕ} {cls : α → List (ℕ × ℕ)} (hL : PTime L) (hM : PTime M)
    (hMb : PolyBdd psize M) (hG : PTime G) (hGb : PolyBdd psize G) (hcls : PTime cls) :
    PTime fun a => trips (L a) (M a) (G a) (cls a) := by
  have hA : PTime fun a => (polUL (M a) (G a)).map (aTrip (L a) (M a) (G a)) :=
    (PTime.map' (f := fun y : α × ℕ => aTrip (L y.1) (M y.1) (G y.1) y.2)
      (l := fun a => polUL (M a) (G a))
      (ptime_aTrip (L := fun y : α × ℕ => L y.1) (M := fun y => M y.1) (G := fun y => G y.1)
        (hL.comp' PTime.fst') (hM.comp' PTime.fst') (hG.comp' PTime.fst') (pb_fst hGb) PTime.snd')
      (ptime_polUL hM hMb hG hGb)).of_eq fun a => rfl
  have hGt : PTime fun a => (cls a).map (gTrip (L a) (M a)) :=
    (PTime.map' (f := fun y : α × (ℕ × ℕ) => gTrip (L y.1) (M y.1) y.2) (l := cls)
      (ptime_gTrip (L := fun y : α × (ℕ × ℕ) => L y.1) (M := fun y => M y.1)
        (hL.comp' PTime.fst') (hM.comp' PTime.fst') PTime.snd') hcls).of_eq fun a => rfl
  exact (PTime.list_append.comp' (hA.pair' hGt)).of_eq fun a => rfl

theorem ptime_runsF {L M G : α → ℕ} {cls : α → List (ℕ × ℕ)} (hL : PTime L) (hM : PTime M)
    (hMb : PolyBdd psize M) (hG : PTime G) (hGb : PolyBdd psize G) (hcls : PTime cls) :
    PTime fun a => runsF (L a) (M a) (G a) (cls a) := by
  have hK : PTime fun a => 2 * M a + 1 := ((PTime.const' 2).mul' hM).add' (PTime.const' 1)
  have hcode : PTime fun a => ((trips (L a) (M a) (G a) (cls a)).map (codeT (2 * M a + 1))) :=
    (PTime.map' (f := fun y : α × (ℕ × ℕ × ℕ) => codeT (2 * M y.1 + 1) y.2)
      (l := fun a => trips (L a) (M a) (G a) (cls a))
      (((((PTime.fst'.comp' PTime.snd').mul' (hK.comp' PTime.fst')).add'
        (PTime.fst'.comp' (PTime.snd'.comp' PTime.snd'))).mul' (hK.comp' PTime.fst')).add'
        (PTime.snd'.comp' (PTime.snd'.comp' PTime.snd')))
      (ptime_trips hL hM hMb hG hGb hcls)).of_eq fun a => rfl
  have hdec : PTime fun a => (dedupL ((trips (L a) (M a) (G a) (cls a)).map (codeT (2 * M a + 1)))) :=
    PTime.dedupL.comp' hcode
  exact (PTime.map' (f := fun y : α × ℕ => decT (2 * M y.1 + 1) y.2)
    (l := fun a => dedupL ((trips (L a) (M a) (G a) (cls a)).map (codeT (2 * M a + 1))))
    (((PTime.snd'.div' (hK.comp' PTime.fst')).div' (hK.comp' PTime.fst')).pair'
      (((PTime.snd'.div' (hK.comp' PTime.fst')).mod' (hK.comp' PTime.fst')).pair'
        (PTime.snd'.mod' (hK.comp' PTime.fst'))))
    hdec).of_eq fun a => rfl

end PTB

end ShiftedNP

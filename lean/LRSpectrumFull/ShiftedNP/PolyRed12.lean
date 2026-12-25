import Mathlib
import LRSpectrumFull.ShiftedNP.PolyRed11

/-!
# Link 3a: `PTime` of the anchor part

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  CI build pending.

Generic (in the input type `α`) `PTime` statements for `Bl`, `imgsL`, `polBaseL`, `polUL`, `aSh`,
`aTrip`: they need only `PTime M`, `PTime G` and polynomial bounds on the VALUES `M`, `G`
(used for the ranges `[0, M-1)` and `[0, G)`).
-/

open Finset LonelyNP LonelyNPRegime ShiftedHardness LonelyCx
open LonelyCxGap hiding Lit Form SatL

namespace ShiftedNP

section PTA

variable {α : Type} [Enc α]

theorem ptime_Bl {G : α → ℕ} (hG : PTime G) (hGb : PolyBdd psize G) :
    PTime fun a => Bl (G a) :=
  (PTime.map' (f := fun y : α × ℕ => 6 * y.2 + 1) (l := fun a => List.range (G a))
    (((PTime.const' 6).mul' PTime.snd').add' (PTime.const' 1)) (PTime.list_range hG hGb)).of_eq
    fun a => rfl

theorem ptime_imgsL {B : α → List ℕ} (S : List ℕ) (hB : PTime B) :
    PTime fun a => imgsL S (B a) := by
  have h1 : PTime fun z : (α × ℕ) × ℕ => z.1.2 * z.2 :=
    (PTime.snd'.comp' PTime.fst').mul' PTime.snd'
  have h2 : PTime fun y : α × ℕ => (B y.1).map fun b => y.2 * b :=
    (PTime.map' (f := fun z : (α × ℕ) × ℕ => z.1.2 * z.2) (l := fun y : α × ℕ => B y.1) h1
      (hB.comp' PTime.fst')).of_eq fun y => rfl
  exact (PTime.flatMap' (f := fun y : α × ℕ => (B y.1).map fun b => y.2 * b)
    (l := fun _ => S) h2 (PTime.const' S)).of_eq fun a => rfl

theorem ptime_polBaseL {M G : α → ℕ} (hM : PTime M) (hMb : PolyBdd psize M) (hG : PTime G)
    (hGb : PolyBdd psize G) : PTime fun a => polBaseL (M a) (G a) := by
  have hl : PTime fun a => (List.range (M a - 1)).map fun j => 2 * (j + 1) :=
    (PTime.map' (f := fun y : α × ℕ => 2 * (y.2 + 1)) (l := fun a => List.range (M a - 1))
      ((PTime.const' 2).mul' (PTime.snd'.add' (PTime.const' 1)))
      (PTime.list_range (hM.sub' (PTime.const' 1)) (PolyBdd.of_le (fun a => Nat.sub_le _ _) hMb))).of_eq
      fun a => rfl
  have hc : PTime fun y : α × ℕ => !decide (y.2 ∈ imgsL C9l (Bl (G y.1))) := by
    have hi : PTime fun y : α × ℕ => imgsL C9l (Bl (G y.1)) :=
      ptime_imgsL C9l (B := fun y : α × ℕ => Bl (G y.1)) (ptime_Bl (hG.comp' PTime.fst') (pb_fst hGb))
    exact (PTime.list_elem.comp' (PTime.snd'.pair' hi)).not'
  exact ((PTime.list_filter hc).comp' (PTime.id'.pair' hl)).of_eq fun a => rfl

theorem ptime_polUL {M G : α → ℕ} (hM : PTime M) (hMb : PolyBdd psize M) (hG : PTime G)
    (hGb : PolyBdd psize G) : PTime fun a => polUL (M a) (G a) := by
  have hB := ptime_Bl hG hGb
  have h1 := PTime.list_append.comp' ((ptime_polBaseL hM hMb hG hGb).pair' (ptime_imgsL RAl hB))
  have h2 := PTime.list_append.comp' (h1.pair' (ptime_imgsL RBl hB))
  have h3 := PTime.list_append.comp' (h2.pair' (ptime_imgsL RCl hB))
  exact h3.of_eq fun a => rfl

theorem ptime_aSh {M G u : α → ℕ} (hM : PTime M) (hG : PTime G) (hGb : PolyBdd psize G)
    (hu : PTime u) : PTime fun a => aSh (M a) (G a) (u a) := by
  have hB := ptime_Bl hG hGb
  have mem : ∀ S : List ℕ, PTime fun a => decide (u a ∈ imgsL S (Bl (G a))) := fun S =>
    PTime.list_elem.comp' (hu.pair' (ptime_imgsL S hB))
  have hA : PTime fun a => ((M a + 1, 2 * M a) : ℕ × ℕ) :=
    (hM.add' (PTime.const' 1)).pair' ((PTime.const' 2).mul' hM)
  have hBr : PTime fun a => ((M a - 1, M a) : ℕ × ℕ) :=
    (hM.sub' (PTime.const' 1)).pair' hM
  exact (PTime.ite' (mem RAl) hA (PTime.ite' (mem RBl) hBr
    (PTime.ite' (mem RCl) (PTime.const' ((1, 4) : ℕ × ℕ)) (PTime.const' ((0, 1) : ℕ × ℕ))))).of_eq
    fun a => by unfold aSh; simp

theorem ptime_aTrip {L M G : α → ℕ} (hL : PTime L) (hM : PTime M) (hG : PTime G)
    (hGb : PolyBdd psize G) {u : α → ℕ} (hu : PTime u) :
    PTime fun a => aTrip (L a) (M a) (G a) (u a) := by
  have hs := ptime_aSh hM hG hGb hu
  exact ((hL.mul' hu).pair' ((PTime.fst'.comp' hs).pair' (PTime.snd'.comp' hs))).of_eq fun a => rfl

end PTA

end ShiftedNP

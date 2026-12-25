import Mathlib
import LRSpectrumFull.ShiftedNP.PolyRed13

/-!
# Link 3c: `PTime` of the concrete parameters and of `redF`

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  CI build pending.

Generic in the input type `α`: for `PTime` functions `C : α → ℕ` (with polynomially bounded value) and
`f : α → List (List Lit)`, the functions `Psq, Lq, clsq, Gq, Tq, Mq` and `redF` are `PTime`, and the
values `Gq`, `Mq` are polynomially bounded.
-/

open Finset LonelyNP LonelyNPRegime ShiftedHardness LonelyCx
open LonelyCxGap hiding Lit Form SatL

namespace ShiftedNP

lemma length_dedupL_le (l : List ℕ) : (dedupL l).length ≤ l.length := by
  unfold dedupL
  rw [List.length_map]
  refine (List.length_filter_le _ _).trans ?_
  simp [List.length_zip]

lemma Mq_le (C : ℕ) (φ : List (List Lit)) : Mq C φ ≤ 2 * Tq C φ := by
  have hy : 1 < Tq C φ := by unfold Tq; omega
  have h1 : 2 ^ (Nat.clog 2 (Tq C φ) - 1) < Tq C φ := by
    simpa [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hy
  have hpos : 0 < Nat.clog 2 (Tq C φ) := Nat.clog_pos (by norm_num) hy
  unfold Mq
  rw [nclog_eq 2 _ (le_refl 2)]
  have : 2 ^ Nat.clog 2 (Tq C φ) = 2 * 2 ^ (Nat.clog 2 (Tq C φ) - 1) := by
    rw [← pow_succ']; congr 1 <;> omega
  omega

section PTC

variable {α : Type} [Enc α] {C : α → ℕ} {f : α → List (List Lit)} (hC : PTime C)
  (hb : PolyBdd psize C)
include hC hb

theorem ptime_QB' : PTime fun a => QB (C a) := by
  have hbN : PTime fun a => bN (C a) :=
    (((PTime.const' 2).mul' (((PTime.const' 3).mul' hC).add' (PTime.const' 2))).mul'
      (((PTime.const' 6).mul' hC).add' (PTime.const' 3))).of_eq fun a => rfl
  have h2 : PTime fun a => bN (C a) + 2 := hbN.add' (PTime.const' 2)
  exact ((h2.mul' h2).mul' h2).of_eq fun a => rfl

theorem ptime_bN' : PTime fun a => bN (C a) :=
  (((PTime.const' 2).mul' (((PTime.const' 3).mul' hC).add' (PTime.const' 2))).mul'
    (((PTime.const' 6).mul' hC).add' (PTime.const' 3))).of_eq fun a => rfl

theorem ptime_Psq : PTime fun a => Psq (C a) :=
  ptime_varPrimes (ptime_Nlim hC hb) (pb_Nlim hC hb) hC

theorem ptime_Lq : PTime fun a => Lq (C a) := PTime.list_prod.comp' (ptime_Psq hC hb)

theorem ptime_cls0 : PTime fun a => cls0 (C a) :=
  (PTime.map' (f := fun y : α × ℕ => ((0 : ℕ), y.2)) (l := fun a => Psq (C a))
    ((PTime.const' 0).pair' PTime.snd') (ptime_Psq hC hb)).of_eq fun a => rfl

theorem ptime_cls1 : PTime fun a => cls1 (C a) := by
  have hN2 : PTime fun y : α × ℕ => Nlim (C y.1) + 2 :=
    (ptime_Nlim (C := fun y : α × ℕ => C y.1) (hC.comp' PTime.fst') (pb_fst hb)).add' (PTime.const' 2)
  have hN2b : PolyBdd psize fun y : α × ℕ => Nlim (C y.1) + 2 :=
    (pb_Nlim (C := fun y : α × ℕ => C y.1) (hC.comp' PTime.fst') (pb_fst hb)).add (PolyBdd.const 2)
  have hc : PTime fun z : (α × ℕ) × ℕ => decide (3 ≤ z.2) && decide (z.2 < z.1.2) :=
    ((PTime.const' 3).ble' PTime.snd').and' (((PTime.snd').add' (PTime.const' 1)).ble'
      (PTime.snd'.comp' PTime.fst'))
  have hfl : PTime fun y : α × ℕ => (List.range (Nlim (C y.1) + 2)).filter fun r =>
      decide (3 ≤ r) && decide (r < y.2) :=
    ((PTime.list_filter hc).comp' (PTime.id'.pair' (PTime.list_range hN2 hN2b))).of_eq fun y => rfl
  have hin : PTime fun y : α × ℕ => ((List.range (Nlim (C y.1) + 2)).filter fun r =>
      decide (3 ≤ r) && decide (r < y.2)).map fun r => (r, y.2) :=
    (PTime.map' (f := fun z : (α × ℕ) × ℕ => (z.2, z.1.2))
      (l := fun y : α × ℕ => (List.range (Nlim (C y.1) + 2)).filter fun r =>
        decide (3 ≤ r) && decide (r < y.2))
      (PTime.snd'.pair' (PTime.snd'.comp' PTime.fst')) hfl).of_eq fun y => rfl
  exact (PTime.flatMap' (f := fun y : α × ℕ => ((List.range (Nlim (C y.1) + 2)).filter fun r =>
      decide (3 ≤ r) && decide (r < y.2)).map fun r => (r, y.2)) (l := fun a => Psq (C a)) hin
    (ptime_Psq hC hb)).of_eq fun a => rfl

theorem ptime_cls2 (hf : PTime f) : PTime fun a => cls2 (C a) (f a) := by
  have hQ := ptime_QB' hC hb
  have h1 : PTime fun y : α × List Lit => rrL (Nlim (C y.1)) (C y.1) (QB (C y.1)) y.2 :=
    ptime_rrL (N := fun y : α × List Lit => Nlim (C y.1)) (C := fun y => C y.1)
      (Qm := fun y => QB (C y.1)) (cl := fun y => y.2)
      (ptime_Nlim (C := fun y : α × List Lit => C y.1) (hC.comp' PTime.fst') (pb_fst hb))
      (pb_Nlim (C := fun y : α × List Lit => C y.1) (hC.comp' PTime.fst') (pb_fst hb))
      (hC.comp' PTime.fst') (hQ.comp' PTime.fst') (pb_fst (pbn pb_QB hb)) PTime.snd'
  have h2 : PTime fun y : α × List Lit => qL (Nlim (C y.1)) (C y.1) y.2 :=
    ptime_qL (N := fun y : α × List Lit => Nlim (C y.1)) (C := fun y => C y.1) (cl := fun y => y.2)
      (ptime_Nlim (C := fun y : α × List Lit => C y.1) (hC.comp' PTime.fst') (pb_fst hb))
      (pb_Nlim (C := fun y : α × List Lit => C y.1) (hC.comp' PTime.fst') (pb_fst hb))
      (hC.comp' PTime.fst') PTime.snd'
  exact (PTime.map' (f := fun y : α × List Lit =>
    (rrL (Nlim (C y.1)) (C y.1) (QB (C y.1)) y.2, qL (Nlim (C y.1)) (C y.1) y.2)) (l := f)
    (h1.pair' h2) hf).of_eq fun a => rfl

theorem ptime_clsq (hf : PTime f) : PTime fun a => clsq (C a) (f a) :=
  (PTime.list_append.comp' ((PTime.list_append.comp' ((ptime_cls0 hC hb).pair' (ptime_cls1 hC hb))).pair'
    (ptime_cls2 hC hb hf))).of_eq fun a => rfl

theorem ptime_gcode {c : α → ℕ × ℕ} (hc : PTime c) : PTime fun a => gcode (C a) (c a) := by
  have hKb : PTime fun a => Kb (C a) :=
    (((ptime_QB' hC hb).add' (ptime_bN' hC hb)).add' (PTime.const' 2)).of_eq fun a => rfl
  exact (((PTime.snd'.comp' hc).mul' hKb).add'
    (ptime_ccOf (PTime.fst'.comp' hc) (PTime.snd'.comp' hc))).of_eq fun a => rfl

theorem ptime_Gq (hf : PTime f) : PTime fun a => Gq (C a) (f a) := by
  have hm : PTime fun a => (clsq (C a) (f a)).map (gcode (C a)) :=
    (PTime.map' (f := fun y : α × (ℕ × ℕ) => gcode (C y.1) y.2)
      (l := fun a => clsq (C a) (f a))
      (ptime_gcode (C := fun y : α × (ℕ × ℕ) => C y.1) (hC.comp' PTime.fst') (pb_fst hb) PTime.snd')
      (ptime_clsq hC hb hf)).of_eq fun a => rfl
  exact (PTime.list_length.comp' (PTime.dedupL.comp' hm)).of_eq fun a => rfl

theorem pb_Gq (hf : PTime f) : PolyBdd psize fun a => Gq (C a) (f a) := by
  have h1 := pb_len_of (ptime_clsq hC hb hf)
  refine PolyBdd.of_le (fun a => ?_) h1
  unfold Gq
  refine (length_dedupL_le _).trans ?_
  simp

theorem ptime_Tq (hf : PTime f) : PTime fun a => Tq (C a) (f a) :=
  ((((((PTime.const' 576).mul' (ptime_Gq hC hb hf)).add' (PTime.const' 4)).add' (ptime_QB' hC hb)).add'
    (ptime_bN' hC hb)).add' (PTime.const' 2)).of_eq fun a => rfl

theorem pb_Tq (hf : PTime f) : PolyBdd psize fun a => Tq (C a) (f a) :=
  ((((((PolyBdd.const 576).mul (pb_Gq hC hb hf)).add (PolyBdd.const 4)).add (pbn pb_QB hb)).add
    (pbn pb_bN hb)).add (PolyBdd.const 2))

theorem ptime_Mq (hf : PTime f) : PTime fun a => Mq (C a) (f a) := by
  have hT := ptime_Tq hC hb hf
  have hex : PTime fun a => nclog 2 (Tq (C a) (f a)) := PTime.nclog (PTime.const' 2) hT
  have hexb : PolyBdd psize fun a => nclog 2 (Tq (C a) (f a)) :=
    PolyBdd.of_le (fun a => nclog_le _ _) ((PTime.size_bdd hT).add (PolyBdd.const 1))
  exact (PTime.nat_pow_bdd (PTime.const' 2) hex hexb).of_eq fun a => rfl

theorem pb_Mq (hf : PTime f) : PolyBdd psize fun a => Mq (C a) (f a) :=
  PolyBdd.of_le (fun a => Mq_le _ _) ((PolyBdd.const 2).mul (pb_Tq hC hb hf))

theorem ptime_redF (hf : PTime f) : PTime fun a => redF (C a) (f a) :=
  ptime_runsF (L := fun a => Lq (C a)) (M := fun a => Mq (C a) (f a)) (G := fun a => Gq (C a) (f a))
    (cls := fun a => clsq (C a) (f a)) (ptime_Lq hC hb) (ptime_Mq hC hb hf) (pb_Mq hC hb hf)
    (ptime_Gq hC hb hf) (pb_Gq hC hb hf) (ptime_clsq hC hb hf)

end PTC

end ShiftedNP

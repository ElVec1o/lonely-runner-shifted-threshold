/-
# The parameters and the list-level map as `PTime` functions (P1, part 4).   STATUS: written, NOT compiled.

IMPORTANT STATUS NOTE (same as `CxGap5d`).  `PTime` is the project's function algebra `PT`, which
`PTime.tm2_fin` turns into polynomial-time Mathlib multi-stack machines (`NPComplete.polyRed_machine`).

The input is `x = (u, φ) : GIn = List Unit × Form`: `ν = |u|` is the number of variables (unary, so that all
ranges are polynomial in the input size), `φ` the list formula.  The gap factor `C` and the target numerator
`a0` are FIXED constants.

* `gnu x = ν`, `gm x = |φ|`
* `gN, gP, gT, gM, gH, gRh`   `N = NlimG C ν`, `p_ν`, `T = ν + 2C(ν p_ν + |φ|) + 1`,
                               `M = 2^⌈log_2 max(8C, p_ν^3+1, T)⌉`, `h = hcG C M`, `Rh = h M`
* `gPs, gYs, gInp`            primes, exclusions (offsets 1), the input of `Inp.famV`
* `gV0`                       `dedupL (Inp.famV (gInp C x))`
* `gPad`                      the padding list `(1 + M (Σ V0 + i)) L`, `i < a0 M - 1 - |V0|`
* `gapMap C a0 x = gV0 ++ gPad`

`ptime_gapMap : PTime (gapMap C a0)`.  The value equalities (`gM_eq`, `gH_eq`) and the polynomial bounds
(`pb_gM`, `pb_gH`, ...) are proved here as well.
-/
import Mathlib
import LRSpectrumFull.CxGap5d
import LRSpectrumFull.GapHardness.G1Plain
import LRSpectrumFull.GapHardness.PTimeDefs
import LRSpectrumFull.GapHardness.PTimeData

namespace GapHardness

open LonelyCx LonelyCxGap LonelyNP LonelyNPGap LonelyNPRegime LonelyNPGap2

/-! ## 1. Polymorphic `PTime` lemmas for the new list objects (`C` a constant) -/

section Poly
variable {α : Type} [Enc α]

theorem ptime_NlimG {ν : α → ℕ} (C : ℕ) (hν : PTime ν) : PTime fun a => NlimG C (ν a) := by
  have h1 : PTime fun a => 2 * C + ν a + 1 :=
    ((((PTime.const' 2).mul' (PTime.const' C)).add' hν).add' (PTime.const' 1))
  exact (((PTime.const' 2).mul' ((((PTime.const' 2).mul' (PTime.const' C)).add' hν).add'
    (PTime.const' 2))).mul'
    (((PTime.const' 2).mul' (PTime.nat_size.comp' h1)).add' (PTime.const' 1))).of_eq fun a => rfl

theorem pb_bNG {ν : α → ℕ} (C : ℕ) (hb : PolyBdd psize ν) :
    PolyBdd psize fun a => bNG C (ν a) :=
  ((PolyBdd.const 2).mul ((((PolyBdd.const 2).mul (PolyBdd.const C)).add hb).add
    (PolyBdd.const 2))).mul
    (((PolyBdd.const 2).mul ((((PolyBdd.const 2).mul (PolyBdd.const C)).add hb).add
      (PolyBdd.const 1))).add (PolyBdd.const 1))

theorem pb_NlimG {ν : α → ℕ} (C : ℕ) (hb : PolyBdd psize ν) :
    PolyBdd psize fun a => NlimG C (ν a) :=
  PolyBdd.of_le (fun a => NlimG_le C (ν a)) (pb_bNG C hb)

theorem ptime_varPrimesG {N ν : α → ℕ} (C : ℕ) (hN : PTime N) (hb : PolyBdd psize N)
    (hν : PTime ν) : PTime fun a => varPrimesG (N a) C (ν a) := by
  have hcn : PTime fun y : α × ℕ => cntLt (N y.1) y.2 :=
    ptime_cntLt (N := fun y : α × ℕ => N y.1) (p := fun y => y.2) (hN.comp' PTime.fst')
      (pb_fst hb) PTime.snd'
  have hc : PTime fun y : α × ℕ =>
      decide (2 * C ≤ cntLt (N y.1) y.2) && decide (cntLt (N y.1) y.2 < 2 * C + ν y.1) :=
    (((PTime.const' 2).mul' (PTime.const' C)).ble' hcn).and'
      ((hcn.add' (PTime.const' 1)).ble'
        (((PTime.const' 2).mul' (PTime.const' C)).add' (hν.comp' PTime.fst')))
  exact ((PTime.list_filter hc).comp' (PTime.id'.pair' (ptime_primesTo hN hb))).of_eq fun a => rfl

theorem ptime_hcG {M : α → ℕ} (C : ℕ) (hM : PTime M) (hMb : PolyBdd psize M) :
    PTime fun a => hcG C (M a) := by
  have hlo : PTime fun a => loG C (M a) :=
    ((((PTime.const' 4).mul' (PTime.const' C)).mul'
      (((PTime.const' 2).mul' (PTime.const' C)).add' (PTime.const' 1))).mul' hM).of_eq fun a => rfl
  have hlob : PolyBdd psize fun a => loG C (M a) :=
    (((PolyBdd.const 4).mul (PolyBdd.const C)).mul
      (((PolyBdd.const 2).mul (PolyBdd.const C)).add (PolyBdd.const 1))).mul hMb
  have hlist : PTime fun a => (List.range (loG C (M a) + 1)).map (· + loG C (M a)) :=
    PTime.map' (f := fun y : α × ℕ => y.2 + loG C (M y.1))
      (l := fun a => List.range (loG C (M a) + 1))
      (PTime.snd'.add' (hlo.comp' PTime.fst'))
      (PTime.list_range (n := fun a => loG C (M a) + 1) (hlo.add' (PTime.const' 1))
        (hlob.add (PolyBdd.const 1)))
  have hP : PTime fun y : α × ℕ => decide (2 ≤ y.2) && divTest (2 * loG C (M y.1)) y.2 :=
    ((PTime.const' 2).ble' PTime.snd').and'
      (ptime_divTest (N := fun y : α × ℕ => 2 * loG C (M y.1)) (m := fun y => y.2)
        ((PTime.const' 2).mul' (hlo.comp' PTime.fst')) (pb_fst ((PolyBdd.const 2).mul hlob))
        PTime.snd')
  exact (ptime_selMin hlist hP).of_eq fun a => rfl

theorem pb_hcG {M : α → ℕ} (C : ℕ) (hMb : PolyBdd psize M) :
    PolyBdd psize fun a => hcG C (M a) := by
  have hlob : PolyBdd psize fun a => loG C (M a) :=
    (((PolyBdd.const 4).mul (PolyBdd.const C)).mul
      (((PolyBdd.const 2).mul (PolyBdd.const C)).add (PolyBdd.const 1))).mul hMb
  exact PolyBdd.of_le (fun a => hcG_le C (M a)) ((PolyBdd.const 2).mul hlob)

theorem ptime_yClG {N Qm Rh h : α → ℕ} {cl : α → List Lit} (C : ℕ) (hN : PTime N)
    (hNb : PolyBdd psize N) (hQm : PTime Qm) (hQb : PolyBdd psize Qm) (hRh : PTime Rh)
    (hRb : PolyBdd psize Rh) (hh : PTime h) (hcl : PTime cl) :
    PTime fun a => yClG (N a) C (Qm a) (Rh a) (h a) (cl a) :=
  ((ptime_c0L hN hNb (PTime.const' C) hQm hQb hRh hRb hh hcl).pair'
    ((ptime_qL hN hNb (PTime.const' C) hcl).pair' (PTime.const' 1))).of_eq fun a => rfl

theorem ptime_yUnG {N ν Rh h : α → ℕ} (C : ℕ) (hN : PTime N) (hNb : PolyBdd psize N)
    (hν : PTime ν) (hRh : PTime Rh) (hRb : PolyBdd psize Rh) (hh : PTime h) :
    PTime fun a => yUnG (N a) C (ν a) (Rh a) (h a) := by
  have hRange : PTime fun y : α × ℕ => List.range (N y.1 + 2) :=
    PTime.list_range (n := fun y : α × ℕ => N y.1 + 2) ((hN.comp' PTime.fst').add' (PTime.const' 2))
      (pb_fst (hNb.add (PolyBdd.const 2)))
  have hcond : PTime fun z : (α × ℕ) × ℕ => decide (3 ≤ z.2) && decide (z.2 < z.1.2) :=
    ((PTime.const' 3).ble' PTime.snd').and'
      ((PTime.snd'.add' (PTime.const' 1)).ble' (PTime.snd'.comp' PTime.fst'))
  have hL : PTime fun y : α × ℕ =>
      (List.range (N y.1 + 2)).filter fun r => decide (3 ≤ r) && decide (r < y.2) :=
    (PTime.list_filter hcond).comp' (PTime.id'.pair' hRange)
  have hg : PTime fun z : (α × ℕ) × ℕ => (cfunC (Rh z.1.1) (h z.1.1) z.2 z.1.2, z.1.2, 1) := by
    have hc : PTime fun z : (α × ℕ) × ℕ => cfunC (Rh z.1.1) (h z.1.1) z.2 z.1.2 :=
      ptime_cfunC (R := fun z : (α × ℕ) × ℕ => Rh z.1.1) (h := fun z => h z.1.1)
        (r := fun z => z.2) (q := fun z => z.1.2)
        (hRh.comp' (PTime.fst'.comp' PTime.fst')) (pb_fst (pb_fst hRb))
        (hh.comp' (PTime.fst'.comp' PTime.fst')) PTime.snd' (PTime.snd'.comp' PTime.fst')
    exact hc.pair' ((PTime.snd'.comp' PTime.fst').pair' (PTime.const' 1))
  have hf : PTime fun y : α × ℕ =>
      ((List.range (N y.1 + 2)).filter fun r => decide (3 ≤ r) && decide (r < y.2)).map
        fun r => (cfunC (Rh y.1) (h y.1) r y.2, y.2, 1) := PTime.map' hg hL
  exact (PTime.flatMap' hf (ptime_varPrimesG C hN hNb hν)).of_eq fun a => rfl

theorem ptime_YslG {N ν Qm Rh h : α → ℕ} {φ : α → Form} (C : ℕ) (hN : PTime N)
    (hNb : PolyBdd psize N) (hν : PTime ν) (hQm : PTime Qm) (hQb : PolyBdd psize Qm)
    (hRh : PTime Rh) (hRb : PolyBdd psize Rh) (hh : PTime h) (hφ : PTime φ) :
    PTime fun a => YslG (N a) C (ν a) (Qm a) (Rh a) (h a) (φ a) := by
  have hy : PTime fun y : α × List Lit =>
      yClG (N y.1) C (Qm y.1) (Rh y.1) (h y.1) y.2 :=
    ptime_yClG (N := fun y : α × List Lit => N y.1) (Qm := fun y => Qm y.1)
      (Rh := fun y => Rh y.1) (h := fun y => h y.1) (cl := fun y => y.2) C
      (hN.comp' PTime.fst') (pb_fst hNb) (hQm.comp' PTime.fst') (pb_fst hQb)
      (hRh.comp' PTime.fst') (pb_fst hRb) (hh.comp' PTime.fst') PTime.snd'
  exact (PTime.list_append.comp' ((ptime_yUnG C hN hNb hν hRh hRb hh).pair'
    (PTime.map' hy hφ))).of_eq fun a => rfl

end Poly

/-! ## 2. The parameters as functions of the input -/

/-- The input of the map: unary `ν` and the list formula. -/
abbrev GIn := List Unit × Form

def gnu (x : GIn) : ℕ := x.1.length
def gm (x : GIn) : ℕ := x.2.length

theorem ptime_gnu : PTime gnu := PTime.list_length.comp' PTime.fst'
theorem ptime_gm : PTime gm := PTime.list_length.comp' PTime.snd'
theorem pb_gnu : PolyBdd psize gnu := pb_len_of (f := fun x : GIn => x.1) PTime.fst'
theorem pb_gm : PolyBdd psize gm := pb_len_of (f := fun x : GIn => x.2) PTime.snd'

def gN (C : ℕ) (x : GIn) : ℕ := NlimG C (gnu x)
def gP (C : ℕ) (x : GIn) : ℕ := primeAtIdx (gN C x) (2 * C + gnu x)
def gT (C : ℕ) (x : GIn) : ℕ := gnu x + 2 * C * (gnu x * gP C x + gm x) + 1
def gM (C : ℕ) (x : GIn) : ℕ :=
  2 ^ nclog 2 (max (max (8 * C) (gP C x ^ 3 + 1)) (gT C x))
def gH (C : ℕ) (x : GIn) : ℕ := hcG C (gM C x)
def gRh (C : ℕ) (x : GIn) : ℕ := gH C x * gM C x
def gPs (C : ℕ) (x : GIn) : List ℕ := varPrimesG (gN C x) C (gnu x)
def gYs (C : ℕ) (x : GIn) : List (ℕ × ℕ × ℕ) :=
  YslG (gN C x) C (gnu x) (gM C x) (gRh C x) (gH C x) x.2

/-- The input of `Inp.famV`. -/
def gInp (C : ℕ) (x : GIn) : Inp :=
  (unaryL C, unaryL (gM C x), unaryL (gH C x), Bc C, gPs C x, gYs C x)

def gV0 (C : ℕ) (x : GIn) : List ℕ := dedupL (Inp.famV (gInp C x))

/-- The padding list. -/
def gPad (C a0 : ℕ) (x : GIn) : List ℕ :=
  (List.range (a0 * gM C x - 1 - (gV0 C x).length)).map fun i =>
    (1 + gM C x * ((gV0 C x).sum + i)) * Inp.L (gInp C x)

/-- **The map of the constant-gap reduction** (list of distinct speeds). -/
def gapMap (C a0 : ℕ) (x : GIn) : List ℕ := gV0 C x ++ gPad C a0 x

/-! ### values -/

lemma gN_eq (C : ℕ) (x : GIn) : gN C x = NlimG C (gnu x) := rfl

lemma gP_eq (C : ℕ) (x : GIn) : gP C x = pr C (gnu x) := primeAtIdx_prG' C (gnu x)

lemma gM_eq (C : ℕ) (x : GIn) : gM C x = Mpl C (pr C (gnu x)) (gT C x) := by
  unfold gM Mpl
  rw [nclog_eq 2 _ (by norm_num), gP_eq]

lemma gM_pos (C : ℕ) (x : GIn) : 1 ≤ gM C x := Nat.one_le_two_pow

lemma gH_eq (C : ℕ) (hC : 1 ≤ C) (x : GIn) :
    gH C x = hp C (Mpl C (pr C (gnu x)) (gT C x)) := by
  unfold gH
  rw [hcG_eq C _ hC (gM_pos C x), gM_eq]

/-! ### polynomial bounds -/

def bPG (C ν : ℕ) : ℕ := bNG C ν + 1
def bTG (C ν m : ℕ) : ℕ := ν + 2 * C * (ν * bPG C ν + m) + 1
def bMG (C ν m : ℕ) : ℕ :=
  2 * (8 * C + (bPG C ν * bPG C ν * bPG C ν + 1) + bTG C ν m)

lemma gP_le (C : ℕ) (x : GIn) : gP C x ≤ bPG C (gnu x) :=
  selMin_le (primesTo_nodup _) (fun y hy =>
    ((mem_primesTo _ _).1 hy).2.trans (Nat.add_le_add_right (NlimG_le C (gnu x)) 1))

lemma gT_le (C : ℕ) (x : GIn) : gT C x ≤ bTG C (gnu x) (gm x) := by
  unfold gT bTG
  have h := gP_le C x
  have h1 : gnu x * gP C x ≤ gnu x * bPG C (gnu x) := Nat.mul_le_mul_left _ h
  have h2 : gnu x * gP C x + gm x ≤ gnu x * bPG C (gnu x) + gm x := by omega
  have h3 := Nat.mul_le_mul_left (2 * C) h2
  omega

lemma gM_le (C : ℕ) (hC : 1 ≤ C) (x : GIn) : gM C x ≤ bMG C (gnu x) (gm x) := by
  unfold gM
  rw [nclog_eq 2 _ (by norm_num)]
  have hy : 1 < max (max (8 * C) (gP C x ^ 3 + 1)) (gT C x) :=
    lt_of_lt_of_le (show 1 < 8 * C by omega) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine (two_pow_clog_le _ hy).trans ?_
  have hP := gP_le C x
  have hP3 : gP C x ^ 3 ≤ bPG C (gnu x) * bPG C (gnu x) * bPG C (gnu x) := by
    calc gP C x ^ 3 ≤ (bPG C (gnu x)) ^ 3 := Nat.pow_le_pow_left hP 3
      _ = bPG C (gnu x) * bPG C (gnu x) * bPG C (gnu x) := by ring
  have hT := gT_le C x
  have hmax : max (max (8 * C) (gP C x ^ 3 + 1)) (gT C x) ≤
      8 * C + (bPG C (gnu x) * bPG C (gnu x) * bPG C (gnu x) + 1) + bTG C (gnu x) (gm x) :=
    max_le (max_le (by omega) (by omega)) (by omega)
  unfold bMG
  omega

theorem pb_bPG (C : ℕ) : PolyBdd psize fun x : GIn => bPG C (gnu x) :=
  (pb_bNG C pb_gnu).add (PolyBdd.const 1)

theorem pb_bTG (C : ℕ) : PolyBdd psize fun x : GIn => bTG C (gnu x) (gm x) :=
  (pb_gnu.add (((PolyBdd.const 2).mul (PolyBdd.const C)).mul
    ((pb_gnu.mul (pb_bPG C)).add pb_gm))).add (PolyBdd.const 1)

theorem pb_bMG (C : ℕ) : PolyBdd psize fun x : GIn => bMG C (gnu x) (gm x) :=
  (PolyBdd.const 2).mul ((((PolyBdd.const 8).mul (PolyBdd.const C)).add
    ((((pb_bPG C).mul (pb_bPG C)).mul (pb_bPG C)).add (PolyBdd.const 1))).add (pb_bTG C))

/-! ### `PTime` -/

theorem ptime_gN (C : ℕ) : PTime (gN C) := ptime_NlimG C ptime_gnu

theorem pb_gN (C : ℕ) : PolyBdd psize (gN C) := pb_NlimG C pb_gnu

theorem ptime_gP (C : ℕ) : PTime (gP C) :=
  (ptime_primeAtIdx (N := gN C) (n := fun x : GIn => 2 * C + gnu x) (ptime_gN C) (pb_gN C)
    (((PTime.const' 2).mul' (PTime.const' C)).add' ptime_gnu)).of_eq fun a => rfl

theorem ptime_gT (C : ℕ) : PTime (gT C) :=
  ((ptime_gnu.add' (((PTime.const' 2).mul' (PTime.const' C)).mul'
    ((ptime_gnu.mul' (ptime_gP C)).add' ptime_gm))).add' (PTime.const' 1)).of_eq fun a => rfl

theorem ptime_gM (C : ℕ) : PTime (gM C) := by
  have hcube : PTime fun x : GIn => gP C x ^ 3 + 1 :=
    ((((ptime_gP C).mul' (ptime_gP C)).mul' (ptime_gP C)).add' (PTime.const' 1)).of_eq
      fun x => by ring
  have hmax : PTime fun x : GIn => max (max (8 * C) (gP C x ^ 3 + 1)) (gT C x) :=
    ptime_max (ptime_max ((PTime.const' 8).mul' (PTime.const' C)) hcube) (ptime_gT C)
  have hex : PTime fun x : GIn => nclog 2 (max (max (8 * C) (gP C x ^ 3 + 1)) (gT C x)) :=
    PTime.nclog (PTime.const' 2) hmax
  have hexb : PolyBdd psize fun x : GIn =>
      nclog 2 (max (max (8 * C) (gP C x ^ 3 + 1)) (gT C x)) :=
    PolyBdd.of_le (fun x => nclog_le _ _) ((PTime.size_bdd hmax).add (PolyBdd.const 1))
  exact (PTime.nat_pow_bdd (PTime.const' 2) hex hexb).of_eq fun a => rfl

theorem pb_gM (C : ℕ) (hC : 1 ≤ C) : PolyBdd psize (gM C) :=
  PolyBdd.of_le (fun x => gM_le C hC x) (pb_bMG C)

theorem ptime_gH (C : ℕ) (hC : 1 ≤ C) : PTime (gH C) := ptime_hcG C (ptime_gM C) (pb_gM C hC)

theorem pb_gH (C : ℕ) (hC : 1 ≤ C) : PolyBdd psize (gH C) := pb_hcG C (pb_gM C hC)

theorem ptime_gRh (C : ℕ) (hC : 1 ≤ C) : PTime (gRh C) := (ptime_gH C hC).mul' (ptime_gM C)

theorem pb_gRh (C : ℕ) (hC : 1 ≤ C) : PolyBdd psize (gRh C) := (pb_gH C hC).mul (pb_gM C hC)

theorem ptime_gPs (C : ℕ) : PTime (gPs C) :=
  ptime_varPrimesG C (ptime_gN C) (pb_gN C) ptime_gnu

theorem ptime_gYs (C : ℕ) (hC : 1 ≤ C) : PTime (gYs C) :=
  ptime_YslG C (ptime_gN C) (pb_gN C) ptime_gnu (ptime_gM C) (pb_gM C hC) (ptime_gRh C hC)
    (pb_gRh C hC) (ptime_gH C hC) PTime.snd'

theorem ptime_gInp (C : ℕ) (hC : 1 ≤ C) : PTime (gInp C) :=
  ((ptime_unaryL (PTime.const' C) (PolyBdd.const C)).pair'
    ((ptime_unaryL (ptime_gM C) (pb_gM C hC)).pair'
      ((ptime_unaryL (ptime_gH C hC) (pb_gH C hC)).pair'
        ((PTime.const' (Bc C)).pair' ((ptime_gPs C).pair' (ptime_gYs C hC)))))).of_eq fun a => rfl

theorem ptime_gV0 (C : ℕ) (hC : 1 ≤ C) : PTime (gV0 C) :=
  (PTime.dedupL.comp' (ptime_famV.comp' (ptime_gInp C hC))).of_eq fun a => rfl

theorem ptime_gPad (C a0 : ℕ) (hC : 1 ≤ C) : PTime (gPad C a0) := by
  have hn : PTime fun x : GIn => a0 * gM C x - 1 - (gV0 C x).length :=
    (((PTime.const' a0).mul' (ptime_gM C)).sub' (PTime.const' 1)).sub'
      (PTime.list_length.comp' (ptime_gV0 C hC))
  have hnb : PolyBdd psize fun x : GIn => a0 * gM C x - 1 - (gV0 C x).length :=
    PolyBdd.of_le (fun x => by omega) ((PolyBdd.const a0).mul (pb_gM C hC))
  have hg : PTime fun y : GIn × ℕ =>
      (1 + gM C y.1 * ((gV0 C y.1).sum + y.2)) * Inp.L (gInp C y.1) :=
    (((PTime.const' 1).add' (((ptime_gM C).comp' PTime.fst').mul'
      ((PTime.list_sum.comp' ((ptime_gV0 C hC).comp' PTime.fst')).add' PTime.snd'))).mul'
      (pt_L.comp' ((ptime_gInp C hC).comp' PTime.fst')))
  exact (PTime.map' hg (PTime.list_range hn hnb)).of_eq fun a => rfl

/-- **The map is a `PTime` function** (for fixed `C ≥ 1` and `a0`). -/
theorem ptime_gapMap (C a0 : ℕ) (hC : 1 ≤ C) : PTime (gapMap C a0) := by
  have h := PTime.list_append.comp' ((ptime_gV0 C hC).pair' (ptime_gPad C a0 hC))
  refine PTime.of_eq h ?_
  intro a
  simp only [gapMap]

end GapHardness

#print axioms GapHardness.gM_le
#print axioms GapHardness.ptime_gV0
#print axioms GapHardness.ptime_gapMap

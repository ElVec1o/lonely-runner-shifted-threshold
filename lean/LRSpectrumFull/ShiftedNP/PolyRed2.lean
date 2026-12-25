import LRSpectrumFull.ShiftedNP.PolyRed1

/-!
# Link 1: `normAll` is a `PTime` map

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  A continuous-integration build of this file is pending (see the repository README).

`sat3_polyRed_sat3N : PolyRed SAT3 SAT3N`, an honest polynomial-time many-one reduction in the archive's
`PTime` sense (`CxCore`), from 3-SAT (at most 3 literals per clause) to normalised 3-SAT.
-/

namespace ShiftedNP

open LonelyCx

theorem ptime_renL : PTime renL :=
  ((PTime.const' 2).mul' PTime.fst').pair' PTime.snd'

theorem ptime_litCode : PTime litCode :=
  (((PTime.const' 2).mul' PTime.fst').add' (PTime.b2n.comp' PTime.snd')).of_eq fun l => rfl

theorem ptime_codeLit : PTime codeLit :=
  ((PTime.id'.div' (PTime.const' 2)).pair'
    ((PTime.id'.mod' (PTime.const' 2)).beq' (PTime.const' 1))).of_eq fun c => rfl

theorem ptime_csOf : PTime csOf :=
  (PTime.dedupL.comp' ((PTime.list_map1 ptime_litCode).comp' (PTime.list_map1 ptime_renL))).of_eq fun _ => rfl

theorem ptime_litsOf : PTime litsOf :=
  ((PTime.list_map1 ptime_codeLit).comp' ptime_csOf).of_eq fun _ => rfl

theorem ptime_tautB : PTime tautB := by
  have hin : PTime fun z : (List ℕ × ℕ) × ℕ =>
      decide (z.1.2 / 2 = z.2 / 2) && !decide (z.1.2 = z.2) :=
    (((PTime.snd'.comp' PTime.fst').div' (PTime.const' 2)).beq'
      (PTime.snd'.div' (PTime.const' 2))).and'
      (((PTime.snd'.comp' PTime.fst').beq' PTime.snd').not')
  have hinner : PTime fun w : List ℕ × ℕ => w.1.any fun c' => decide (w.2 / 2 = c' / 2) && !decide (w.2 = c') :=
    PTime.any' hin PTime.fst'
  exact (PTime.any' hinner PTime.id').of_eq fun cs => by
    unfold tautB
    congr 1; funext c; congr 1; funext c'; simp

theorem ptime_pads : PTime pads := by
  have h0 : PTime fun k : ℕ => decide (k = 0) := PTime.id'.beq' (PTime.const' 0)
  have h1 : PTime fun k : ℕ => decide (k = 1) := PTime.id'.beq' (PTime.const' 1)
  refine (PTime.ite' h0 (PTime.const' [[(1, true), (3, true)], [(1, false), (3, true)], [(1, true), (3, false)],
      [(1, false), (3, false)]]) (PTime.ite' h1 (PTime.const' [[(1, true)], [(1, false)]])
      (PTime.const' [[]]))).of_eq fun k => ?_
  unfold pads
  by_cases a : k = 0 <;> by_cases b : k = 1 <;> simp [a, b]

theorem ptime_normClause : PTime normClause := by
  have hl : PTime fun cl : List Lit => pads (csOf cl).length :=
    ptime_pads.comp' (PTime.list_length.comp' ptime_csOf)
  have hf : PTime fun z : List Lit × List Lit => litsOf z.1 ++ z.2 :=
    PTime.list_append.comp' ((ptime_litsOf.comp' PTime.fst').pair' PTime.snd')
  have hm := PTime.map' hf hl
  have ht : PTime fun cl : List Lit => tautB (csOf cl) := ptime_tautB.comp' ptime_csOf
  refine (PTime.ite' ht (PTime.const' []) (hm.of_eq fun _ => rfl)).of_eq fun cl => ?_
  unfold normClause
  rfl

theorem ptime_normAll : PTime normAll := by
  have hc : PTime fun w : Unit × List Lit => decide (w.2.length ≤ 3) :=
    PTime.ble' (PTime.list_length.comp' PTime.snd') (PTime.const' 3)
  have hall : PTime fun φ : List (List Lit) => φ.all fun cl => decide (cl.length ≤ 3) :=
    ((PTime.list_all hc).comp' ((PTime.const' ()).pair' PTime.id')).of_eq fun φ => rfl
  have hfm : PTime fun φ : List (List Lit) => φ.flatMap normClause :=
    ((PTime.list_flatMap (f := fun w : Unit × List Lit => normClause w.2)
      (ptime_normClause.comp' PTime.snd')).comp' ((PTime.const' ()).pair' PTime.id')).of_eq fun φ => rfl
  exact (PTime.ite' hall hfm (PTime.const' U0)).of_eq fun φ => rfl

/-- **Link 1.** Polynomial-time many-one reduction from 3-SAT to normalised 3-SAT. -/
theorem sat3_polyRed_sat3N : PolyRed SAT3 SAT3N := ⟨normAll, ptime_normAll, sat3_iff_sat3N⟩

end ShiftedNP

open ShiftedNP in
#print axioms sat3_polyRed_sat3N

/-
# Cook-Levin side, step 2: `exactToSat` is computable in `PTime`

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  A continuous-integration build of this file is pending (see the repository README).

Only the combinators already used for `tcspToExact` / `sat3ToTcsp` (`KarpCSP.lean`): `map'`, `flatMap'`, `list_enum`, `ite'`, `ptime_pair`, append.
-/
import LRSpectrumFull.CookSAT.ExactSat

namespace LonelyCx

open LonelyNP

theorem ptime_ovar : PTime fun v : ℕ => ovar v :=
  ((PTime.const' 2).mul' PTime.id').of_eq fun _ => rfl

theorem ptime_wvar : PTime fun p : ℕ × ℕ => wvar p.1 p.2 :=
  (((PTime.const' 2).mul' ptime_pair).add' (PTime.const' 1)).of_eq fun _ => rfl

theorem ptime_chainCl : PTime fun z : ℕ × (ℕ × ℕ) => chainCl z.1 z.2 := by
  have hw : PTime fun z : ℕ × (ℕ × ℕ) => wvar z.1 z.2.1 :=
    ptime_wvar.comp' (PTime.fst'.pair' (PTime.fst'.comp' PTime.snd'))
  have hw1 : PTime fun z : ℕ × (ℕ × ℕ) => wvar z.1 (z.2.1 + 1) :=
    ptime_wvar.comp' (PTime.fst'.pair' ((PTime.fst'.comp' PTime.snd').add' (PTime.const' 1)))
  have ho : PTime fun z : ℕ × (ℕ × ℕ) => ovar z.2.2 := ptime_ovar.comp' (PTime.snd'.comp' PTime.snd')
  have l1 : PTime fun z : ℕ × (ℕ × ℕ) => (wvar z.1 z.2.1, false) := hw.pair' (PTime.const' false)
  have l2 : PTime fun z : ℕ × (ℕ × ℕ) => (ovar z.2.2, true) := ho.pair' (PTime.const' true)
  have l3 : PTime fun z : ℕ × (ℕ × ℕ) => (wvar z.1 (z.2.1 + 1), true) := hw1.pair' (PTime.const' true)
  have e : PTime fun z : ℕ × (ℕ × ℕ) => ([] : List Lit) := PTime.const' []
  exact (PTime.cons'.comp' (l1.pair' (PTime.cons'.comp' (l2.pair'
    (PTime.cons'.comp' (l3.pair' e)))))).of_eq fun z => rfl

theorem ptime_pairCl : PTime fun z : (ℕ × ℕ) × (ℕ × ℕ) => pairCl z.1 z.2 := by
  have hc : PTime fun z : (ℕ × ℕ) × (ℕ × ℕ) => decide (z.1.1 + 1 ≤ z.2.1) :=
    PTime.ble' ((PTime.fst'.comp' PTime.fst').add' (PTime.const' 1)) (PTime.fst'.comp' PTime.snd')
  have la : PTime fun z : (ℕ × ℕ) × (ℕ × ℕ) => (ovar z.1.2, false) :=
    (ptime_ovar.comp' (PTime.snd'.comp' PTime.fst')).pair' (PTime.const' false)
  have lb : PTime fun z : (ℕ × ℕ) × (ℕ × ℕ) => (ovar z.2.2, false) :=
    (ptime_ovar.comp' (PTime.snd'.comp' PTime.snd')).pair' (PTime.const' false)
  have hcl : PTime fun z : (ℕ × ℕ) × (ℕ × ℕ) => [(ovar z.1.2, false), (ovar z.2.2, false)] :=
    PTime.cons'.comp' (la.pair' (PTime.cons'.comp' (lb.pair' (PTime.const' ([] : List Lit)))))
  have h := PTime.ite' hc (PTime.singleton.comp' hcl) (PTime.const' ([] : List (List Lit)))
  refine h.of_eq fun z => ?_
  unfold pairCl
  by_cases hp : z.1.1 < z.2.1
  · have : z.1.1 + 1 ≤ z.2.1 := hp
    simp [hp, this]
  · have : ¬ (z.1.1 + 1 ≤ z.2.1) := hp
    simp [hp, this]

theorem ptime_rowCl : PTime fun z : ℕ × List ℕ => rowCl z.1 z.2 := by
  have hen : PTime fun z : ℕ × List ℕ => (List.range z.2.length).zip z.2 :=
    PTime.list_enum.comp' PTime.snd'
  -- head units
  have u0 : PTime fun z : ℕ × List ℕ => [(wvar z.1 0, true)] :=
    PTime.singleton.comp' ((ptime_wvar.comp' (PTime.fst'.pair' (PTime.const' 0))).pair' (PTime.const' true))
  have uk : PTime fun z : ℕ × List ℕ => [(wvar z.1 z.2.length, false)] :=
    PTime.singleton.comp' ((ptime_wvar.comp' (PTime.fst'.pair'
      (PTime.list_length.comp' PTime.snd'))).pair' (PTime.const' false))
  have hhead : PTime fun z : ℕ × List ℕ => [[(wvar z.1 0, true)], [(wvar z.1 z.2.length, false)]] :=
    PTime.cons'.comp' (u0.pair' (PTime.cons'.comp' (uk.pair' (PTime.const' ([] : List (List Lit))))))
  -- chain clauses
  have hch : PTime fun w : (ℕ × List ℕ) × (ℕ × ℕ) => chainCl w.1.1 w.2 :=
    ptime_chainCl.comp' ((PTime.fst'.comp' PTime.fst').pair' PTime.snd')
  have hB := PTime.map' hch hen
  -- pair clauses
  have hpc : PTime fun w : ((ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => pairCl w.1.2 w.2 :=
    ptime_pairCl.comp' ((PTime.snd'.comp' PTime.fst').pair' PTime.snd')
  have hen2 : PTime fun w : (ℕ × List ℕ) × (ℕ × ℕ) => (List.range w.1.2.length).zip w.1.2 :=
    PTime.list_enum.comp' (PTime.snd'.comp' PTime.fst')
  have hC1 := PTime.flatMap' hpc hen2
  have hC := PTime.flatMap' hC1 hen
  have h1 := PTime.list_append.comp' (hhead.pair' hB)
  have h2 := PTime.list_append.comp' (h1.pair' hC)
  exact h2.of_eq fun z => rfl

theorem ptime_exactToSat : PTime exactToSat := by
  have hf : PTime fun z : XInst × (ℕ × List ℕ) => rowCl z.2.1 z.2.2 :=
    ptime_rowCl.comp' PTime.snd'
  exact (PTime.flatMap' hf PTime.list_enum).of_eq fun I => rfl

end LonelyCx

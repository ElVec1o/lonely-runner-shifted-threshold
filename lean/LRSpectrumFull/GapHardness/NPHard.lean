/-
# NP-hardness of the constant-gap problem on the Mathlib TM2 chain (P2).   STATUS: written, NOT compiled.

What the existing chain gives (read before writing):
* `CookSAT.Hard`  : `sat3_npTm_hard : NPtmHard SAT3` (every `NPtm` language `PolyRed`-reduces to `SAT3`, the
                    archive's 3-SAT: clauses of at most 3 literals, arbitrary natural variable names, repeated
                    variables and empty clauses allowed).  This is the Cook-Levin source step that
                    `LEAN_G1/MISSING.md` reported as absent (it was added to the tree on 2026-12-26).
* `ShiftedNP.PolyRed1/2` : `sat3_polyRed_sat3N : PolyRed SAT3 SAT3N` (clauses of 2 or 3 literals on DISTINCT
                    variables; `SAT3N φ ↔ ShapeOK φ ∧ SatL φ`).
* `ShiftedNP.PolyRed5/15` : `prepF`, `prepC` (variables renamed to their rank `0 .. k-1`, `PTime`),
                    `wf_prepF : ShapeOK φ → WF (prepC φ) (prepF φ)`, `okB`/`okB_iff` (the Boolean shape test, `PTime`).
* `PTimeMap.G1_PT`: the polynomial-time gap map on padded list formulas `(u, φ)`, `WFg |u| φ`.

This file only glues them:
* `GAPYES a`, `GAPNO a C`   the promise problem on lists of speeds (`GapYes` / `GapNo` of `Defs`).
* `toW`                      `SAT3N`-shape formulas become padded well-formed formulas `(unaryL (prepC φ), prepF φ)`,
                             every other formula becomes the fixed unsatisfiable `badW`; `ptime_toW`, `toW_wf`, `toW_sat`.
* `karpSAT : KarpSAT`        every `NPtm` language has a `PTime` map to padded well-formed 3-CNF with
                             `x ∈ L ↔ SatL`.
* `gap_np_hard`              **every `NPtm` language `PTime`-reduces to the gap problem `GAP(a, C)`**, for every
                             `C ≥ 1` and `a ≥ aLean C + 1` (so for every integer `C ≥ 2`); `gap_np_hard_tm` the
                             machine form (`TM2ComputableInPolyTime`, finite alphabets).

LIMITS (inherited from `NPComplete.lean` and `CookSAT.Hard`): NP is `NPtm` (Mathlib multi-stack machines with
finite alphabets), instances are binary trees over four letters, the reductions are non-uniform in the machine,
`PTime` is the project's function algebra (machine form through `PTime.tm2_fin`).  The statement is a promise
problem: nothing is claimed for lists that are neither yes nor no instances.  Membership of `GAP` in NP is not
claimed.
-/
import Mathlib
import LRSpectrumFull.NPComplete
import LRSpectrumFull.CookSAT.Hard
import LRSpectrumFull.ShiftedNP.PolyRed15
import LRSpectrumFull.GapHardness.PTimeMap

namespace GapHardness

open LonelyCx LonelyCxGap LonelyNP LonelyNPGap LonelyNPRegime Turing LonelyCx.TM2P LonelyCx.TM2Q
  LonelyCx.TM2T LonelyCx.TM2U LonelyCx.BSM

/-! ## 1. The promise problem -/

/-- Yes instances: distinct speeds with `ML = a/(n+1)`. -/
def GAPYES (a : ℕ) : Set (List ℕ) := {V | V.Nodup ∧ GapYes V.toFinset a}

/-- No instances: distinct speeds with `ML < a/(C (n+1))`. -/
def GAPNO (a C : ℕ) : Set (List ℕ) := {V | V.Nodup ∧ GapNo V.toFinset a C}

theorem gapyes_gapno_disjoint (a C : ℕ) (hC : 1 ≤ C) : Disjoint (GAPYES a) (GAPNO a C) :=
  Set.disjoint_left.2 fun V hy hn => gap_disjoint V.toFinset a C hC hy.2 hn.2

/-! ## 2. From normalised 3-SAT to padded well-formed formulas -/

/-- A fixed unsatisfiable padded formula: `(x_0) ∧ (¬ x_0)` on one variable. -/
def badW : List Unit × Form := ([()], [[(0, true)], [(0, false)]])

lemma badW_wf : WFg badW.1.length badW.2 := by
  intro cl hcl
  simp only [badW, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl <;> simp [badW]

lemma badW_unsat : ¬ SatL badW.2 := by
  rintro ⟨f, hf⟩
  obtain ⟨l1, hl1, h1⟩ := hf [(0, true)] (by simp [badW])
  obtain ⟨l2, hl2, h2⟩ := hf [(0, false)] (by simp [badW])
  simp only [List.mem_singleton] at hl1 hl2
  subst hl1
  subst hl2
  have h1' : f 0 = true := h1
  have h2' : f 0 = false := h2
  rw [h1'] at h2'
  exact absurd h2' (by simp)

/-- The padded well-formed formula of a list formula. -/
def toW (φ : List (List (ℕ × Bool))) : List Unit × Form :=
  if ShiftedNP.okB φ = true then (unaryL (ShiftedNP.prepC φ), ShiftedNP.prepF φ) else badW

theorem ptime_toW : PTime toW :=
  (PTime.ite' ShiftedNP.ptime_okB
    ((ptime_unaryL ShiftedNP.ptime_prepC ShiftedNP.pb_prepC).pair' ShiftedNP.ptime_prepF)
    (PTime.const' badW)).of_eq fun φ => rfl

theorem toW_wf (φ : List (List (ℕ × Bool))) : WFg (toW φ).1.length (toW φ).2 := by
  unfold toW
  by_cases h : ShiftedNP.okB φ = true
  · rw [if_pos h]
    show WFg (unaryL (ShiftedNP.prepC φ)).length (ShiftedNP.prepF φ)
    rw [length_unaryL]
    exact (ShiftedNP.wf_prepF (ShiftedNP.okB_iff.1 h)).2
  · rw [if_neg h]
    exact badW_wf

theorem toW_sat (φ : List (List (ℕ × Bool))) : SatL (toW φ).2 ↔ φ ∈ ShiftedNP.SAT3N := by
  by_cases h : ShiftedNP.okB φ = true
  · have hs : ShiftedNP.ShapeOK φ := ShiftedNP.okB_iff.1 h
    unfold toW
    rw [if_pos h, ShiftedNP.sat3N_iff]
    show SatL (ShiftedNP.prepF φ) ↔ _
    exact ⟨fun hh => ⟨hs, (ShiftedNP.satL_prepF φ).2 hh⟩,
      fun hh => (ShiftedNP.satL_prepF φ).1 hh.2⟩
  · unfold toW
    rw [if_neg h, ShiftedNP.sat3N_iff]
    exact ⟨fun hh => absurd hh badW_unsat, fun hh => absurd (ShiftedNP.okB_iff.2 hh.1) h⟩

/-! ## 3. Cook-Levin to padded well-formed 3-CNF -/

/-- Every `NPtm` language has a `PTime` map to padded well-formed 3-CNF preserving membership. -/
def KarpSAT : Prop :=
  ∀ (α : Type) [Enc α] [SerPT α] (L : Set α), NPtm L →
    ∃ g : α → List Unit × Form, PTime g ∧
      ∀ a, WFg (g a).1.length (g a).2 ∧ (a ∈ L ↔ SatL (g a).2)

/-- **Cook-Levin to padded well-formed 3-CNF**, from `sat3_npTm_hard` and `sat3_polyRed_sat3N`. -/
theorem karpSAT : KarpSAT := by
  intro α _ _ L hL
  obtain ⟨f, hf, hfe⟩ := (sat3_npTm_hard α L hL).trans ShiftedNP.sat3_polyRed_sat3N
  refine ⟨fun a => toW (f a), ptime_toW.comp' hf, fun a => ⟨toW_wf (f a), ?_⟩⟩
  rw [hfe a]
  exact (toW_sat (f a)).symm

/-! ## 4. NP-hardness of the gap problem -/

/-- **Theorem G1 as an NP-hardness theorem.**  For `C ≥ 1` and `a ≥ aLean C + 1` every `NPtm` language
reduces, by a `PTime` map, to the promise problem `GAP(a, C)`: members go to yes instances
(`ML = a/(n+1)`), non-members to no instances (`ML < a/(C (n+1))`). -/
theorem gap_np_hard (C : ℕ) (hC : 1 ≤ C) (a0 : ℕ) (ha : aLean C + 1 ≤ a0) :
    ∀ (α : Type) [Enc α] [SerPT α] (L : Set α), NPtm L →
      ∃ f : α → List ℕ, PTime f ∧
        ∀ x, (x ∈ L → f x ∈ GAPYES a0) ∧ (x ∉ L → f x ∈ GAPNO a0 C) := by
  intro α _ _ L hL
  obtain ⟨g, hg, hge⟩ := karpSAT α L hL
  obtain ⟨f, hf, hfs⟩ := G1_PT C hC a0 ha
  refine ⟨fun x => f (g x), hf.comp' hg, fun x => ?_⟩
  obtain ⟨hwf, hiff⟩ := hge x
  obtain ⟨hnd, hy, hn⟩ := hfs (g x) hwf
  exact ⟨fun hx => ⟨hnd, hy (hiff.1 hx)⟩, fun hx => ⟨hnd, hn (fun hs => hx (hiff.2 hs))⟩⟩

/-- Every integer `C ≥ 2`. -/
theorem gap_np_hard_exists (C : ℕ) (hC : 2 ≤ C) :
    ∃ aC : ℕ, ∀ a0 : ℕ, aC < a0 →
      ∀ (α : Type) [Enc α] [SerPT α] (L : Set α), NPtm L →
        ∃ f : α → List ℕ, PTime f ∧
          ∀ x, (x ∈ L → f x ∈ GAPYES a0) ∧ (x ∉ L → f x ∈ GAPNO a0 C) :=
  ⟨aLean C, fun a0 ha => gap_np_hard C (by omega) a0 ha⟩

/-- **Machine form**: the reduction is computed by a polynomial-time multi-stack machine with finite
stack alphabets (`PTime.tm2_fin`). -/
theorem gap_np_hard_tm (C : ℕ) (hC : 1 ≤ C) (a0 : ℕ) (ha : aLean C + 1 ≤ a0) :
    ∀ (α : Type) [Enc α] [SerPT α] (L : Set α), NPtm L →
      ∃ f : α → List ℕ, (∀ x, (x ∈ L → f x ∈ GAPYES a0) ∧ (x ∉ L → f x ∈ GAPNO a0 C)) ∧
        ∃ T : TM2ComputableInPolyTime (fun a => ser (enc a)) (fun b => ser (enc b)) f,
          ∀ k, Finite (T.tm.Γ k) := by
  intro α _ _ L hL
  obtain ⟨f, hf, hfe⟩ := gap_np_hard C hC a0 ha α L hL
  obtain ⟨T, hT⟩ := PTime.tm2_fin hf
  exact ⟨f, hfe, T, hT⟩

end GapHardness

#print axioms GapHardness.toW_sat
#print axioms GapHardness.karpSAT
#print axioms GapHardness.gap_np_hard
#print axioms GapHardness.gap_np_hard_tm

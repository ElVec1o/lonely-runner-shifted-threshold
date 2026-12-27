/-
# Bridge: a list formula of shape `ShapeOK` as `Finset (Clause ν)` data.   STATUS: written, NOT compiled.

Seat LEAN_FIX1, 2026-12-27 (task 4).  `ShiftedNP.ShapeOK φ` (every clause has 2 or 3 literals on distinct variables,
variable names arbitrary naturals) gives `Φ = formSet (prepC φ) (prepF φ) : Finset (Clause (prepC φ))` with
* every clause of cardinality 2 or 3 (not only `<= 3`: the lengths are preserved by `prepF` and the literals are distinct),
* distinct variables inside a clause,
* `Sat Φ <-> ShiftedNP.SatL φ`.
Uses only existing lemmas: `ShiftedNP.wf_prepF`, `ShiftedNP.satL_prepF`, `LonelyCxGap.satL_iff`, `clauseOf_dist`, `clauseOf_image`.
-/
import Mathlib
import LRSpectrumFull.CxGap5d
import LRSpectrumFull.ShiftedNP.PolyRed5

open Finset LonelyNPRegime LonelyCxGap

namespace ShiftedGap

lemma card_clauseOf_eq {C : ℕ} {cl : List (ℕ × Bool)} (hnd : (cl.map Prod.fst).Nodup)
    (hlt : ∀ l ∈ cl, l.1 < C) : (clauseOf C cl).card = cl.length := by
  have h1 : (clauseOf C cl).card = ((clauseOf C cl).image (fun l => (l.1.val, l.2))).card :=
    (Finset.card_image_of_injOn (injC C cl)).symm
  rw [h1, clauseOf_image hlt]
  exact List.toFinset_card_of_nodup (List.Nodup.of_map Prod.fst hnd)

theorem sat3N_to_finset (φ : List (List (ℕ × Bool))) (h : ShiftedNP.ShapeOK φ) :
    ∃ (ν : ℕ) (Φ : Finset (Clause ν)), (∀ cl ∈ Φ, cl.card = 2 ∨ cl.card = 3) ∧
      (∀ cl ∈ Φ, ∀ l ∈ cl, ∀ l' ∈ cl, l.1 = l'.1 → l = l') ∧ (Sat Φ ↔ ShiftedNP.SatL φ) := by
  have hwf := ShiftedNP.wf_prepF h
  refine ⟨ShiftedNP.prepC φ, formSet (ShiftedNP.prepC φ) (ShiftedNP.prepF φ), ?_, ?_, ?_⟩
  · intro Cl hCl
    obtain ⟨cl, hcl, rfl⟩ := mem_formSet.1 hCl
    obtain ⟨_, h3, hnd, hlt⟩ := hwf.2 cl hcl
    have hcl' := hcl
    unfold ShiftedNP.prepF at hcl'
    obtain ⟨cl0, hcl0, hcl0e⟩ := List.mem_map.1 hcl'
    have hlen : cl.length = cl0.length := by
      rw [← hcl0e]
      simp
    have h2 := (h cl0 hcl0).1
    have hcard := card_clauseOf_eq hnd hlt
    omega
  · intro Cl hCl
    obtain ⟨cl, hcl, rfl⟩ := mem_formSet.1 hCl
    exact clauseOf_dist (hwf.2 cl hcl).2.2.1
  · exact (satL_iff hwf).trans (ShiftedNP.satL_prepF φ).symm

end ShiftedGap

#print axioms ShiftedGap.sat3N_to_finset

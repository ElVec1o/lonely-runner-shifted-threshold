import LRSpectrumFull.LonelyNP

/-!
# Loneliness at a rational threshold is decided by at most `∑ v` candidate times (weak hardness only)

STATUS: compiled 2026-12-26 (single-module `lean`, exit 0, no warnings); axioms of all three theorems: propext, Classical.choice, Quot.sound. Written by a Sonnet seat; one `simp` step repaired at compile time.
Intended destination: `programme/lean-mathlib/LRSpectrumFull/UnaryLonelyInP.lean`.

Reuses `LonelyNP.lonely_iff_verify` (itself built on `lonely_endpoint`/`lonely_of_endpoint`).  Content:
the candidate set `cand V = {(v, s) : v ∈ V, s < v}` has exactly `∑ v ∈ V, v` elements, and for
`δ = p/q` loneliness is the decidable statement "some candidate passes `verify` against all of `V`".
Not covered: the shifted analogue (`ShiftedNP.s_endpoint`, needs a candidate set of pairs (runner, k ≤ 2v + a)),
the bridge to `ML` of `MaxLoneliness.lean` (a different framework, `Fin (k+1) → ℤ`), and any
polynomial-time statement on a Turing machine (the loop is NOT formalised as a `PTime` function).
-/

open Finset LonelyNP

namespace LonelyNP

/-- The candidate times `(s + δ)/v`, as pairs `(v, s)` with `v ∈ V`, `s < v`. -/
def cand (V : Finset ℕ) : Finset (Σ _ : ℕ, ℕ) := V.sigma fun v => range v

/-- There are exactly `∑ v ∈ V, v` candidates. -/
theorem card_cand (V : Finset ℕ) : (cand V).card = ∑ v ∈ V, v := by
  simp [cand, Finset.card_sigma]

/-- Loneliness at `p/q` is decided by the finite candidate list: some candidate passes the integer test. -/
theorem lonely_iff_cand (V : Finset ℕ) (hV : V.Nonempty) (hpos : ∀ v ∈ V, 0 < v)
    (p q : ℕ) (hp : 0 < p) (hpq : 2 * p ≤ q) :
    Lonely V ((p : ℝ) / q) ↔
      ((cand V).filter (fun c => ∀ w ∈ V, verify p q c.1 c.2 w)).Nonempty := by
  rw [lonely_iff_verify V hV hpos p q hp hpq]
  constructor
  · rintro ⟨v, hv, s, hs, h⟩
    exact ⟨⟨v, s⟩, by
      simp only [cand, mem_filter, mem_sigma, mem_range]
      exact ⟨⟨hv, hs⟩, h⟩⟩
  · rintro ⟨⟨v, s⟩, hc⟩
    simp only [cand, mem_filter, mem_sigma, mem_range] at hc
    exact ⟨v, hc.1.1, s, hc.1.2, hc.2⟩

/-- Decision form: `Lonely V (p/q)` iff a `Bool` computation over at most `∑ v` candidates returns `true`. -/
theorem lonely_iff_decide (V : Finset ℕ) (hV : V.Nonempty) (hpos : ∀ v ∈ V, 0 < v)
    (p q : ℕ) (hp : 0 < p) (hpq : 2 * p ≤ q) :
    Lonely V ((p : ℝ) / q) ↔
      decide (∃ c ∈ cand V, ∀ w ∈ V, verify p q c.1 c.2 w) = true := by
  rw [decide_eq_true_iff, lonely_iff_cand V hV hpos p q hp hpq]
  simp only [Finset.Nonempty, mem_filter]

end LonelyNP

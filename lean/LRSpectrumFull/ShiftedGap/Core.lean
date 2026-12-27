import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.ShiftedHardness.ShiftPol
import LRSpectrumFull.ShiftedGap.Defs
import LRSpectrumFull.ShiftedGap.Runners
import LRSpectrumFull.ShiftedGap.Distinct

/-!
# Theorem S1, abstract core: any class system with good multipliers plus any decoder

Seat LEAN_S1, 2026-12-26.  STATUS: written, NOT compiled.

`ShSys L S cc dY` packages the hypotheses of the construction on a class system `S ⊂ ℤ × ℕ` with common
modulus `L` and multipliers `cc`:

* moduli divide `L`;
* `1 ≤ c < Q`, `gcd(c, Q) = 1` (the strict bound `c < Q` is load-bearing for the no side, S1_CHECK controls);
* classes with the same `(Q, c)` have the same residue (equivalently: distinct multipliers per modulus);
* goodness: at every solution `x` of the system each constraint runner reads `≥ dY` (yes side).

`s1_core` then gives a `GapWitness`.
-/

open Finset LonelyNP
open scoped Int

namespace ShiftedGap

structure ShSys (L : ℕ) (S : Finset (ℤ × ℕ)) (cc : ℤ × ℕ → ℕ) (dY : ℝ) : Prop where
  pos : ∀ y ∈ S, 0 < y.2 ∧ y.2 ∣ L
  mult : ∀ y ∈ S, 1 ≤ cc y ∧ cc y < y.2 ∧ Nat.Coprime (cc y) y.2
  cons : ∀ y ∈ S, ∀ y' ∈ S, y.2 = y'.2 → cc y = cc y' → y.1 ≡ y'.1 [ZMOD (y.2 : ℤ)]
  good : ∀ x : ℤ, SolvesS S x → ∀ y ∈ S, dY ≤ dist1 ((cc y : ℝ) * ((x : ℝ) - y.1) / y.2)

/-- Distinct multipliers per modulus imply the consistency condition. -/
lemma cons_of_inj {S : Finset (ℤ × ℕ)} {cc : ℤ × ℕ → ℕ}
    (h : ∀ y ∈ S, ∀ y' ∈ S, y.2 = y'.2 → cc y = cc y' → y = y') :
    ∀ y ∈ S, ∀ y' ∈ S, y.2 = y'.2 → cc y = cc y' → y.1 ≡ y'.1 [ZMOD (y.2 : ℤ)] := by
  intro y hy y' hy' hq hc
  have := h y hy y' hy' hq hc
  subst this
  exact Int.ModEq.refl _

/-- Theorem S1, abstract core. -/
theorem s1_core (L : ℕ) (hL : 0 < L) {S : Finset (ℤ × ℕ)} {cc : ℤ × ℕ → ℕ} {dY : ℝ}
    (hS : ShSys L S cc dY) (ks : Finset ℕ) (φ : ℕ → ℝ) (ρ δN : ℝ)
    (hks : ∀ k ∈ ks, 1 ≤ k) (hφ : ∀ k ∈ ks, dY ≤ dist1 (φ k)) (hρ : ρ ≤ δN)
    (hdec : DecCover ks φ ρ δN) :
    GapWitness dY δN (∃ x : ℤ, SolvesS S x) (S.card + ks.card) (runners L cc S ks φ) := by
  refine ⟨⟨?_, ?_⟩, runners_card_le L cc S ks φ, ?_, ?_⟩
  · exact runners_pos L hL cc S ks φ
      (fun y hy => ⟨(hS.pos y hy).1, (hS.pos y hy).2, (hS.mult y hy).1⟩) hks
  · exact runners_distinct L hL cc S ks φ
      (fun y hy => ⟨(hS.pos y hy).1, (hS.pos y hy).2, (hS.mult y hy).1, (hS.mult y hy).2.1,
        (hS.mult y hy).2.2⟩) hS.cons hks
  · rintro ⟨x, hx⟩
    exact runners_yes L hL cc S ks φ dY hS.pos x (hS.good x hx) hφ
  · intro hno
    refine runners_no L hL cc S ks φ ρ δN
      (fun y hy => ⟨(hS.pos y hy).1, (hS.pos y hy).2, (hS.mult y hy).2.1.le⟩) ?_ hρ hdec
    intro x
    by_contra hcon
    push_neg at hcon
    exact hno ⟨x, hcon⟩

end ShiftedGap

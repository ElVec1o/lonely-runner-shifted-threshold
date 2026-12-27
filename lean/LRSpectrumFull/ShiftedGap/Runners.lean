import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.ShiftedHardness.ShiftPol
import LRSpectrumFull.ShiftedGap.Defs

/-!
# Constraint runners and the yes/no lemmas of Theorem S1

Seat LEAN_S1, 2026-12-26.  STATUS: written, NOT compiled.

Time decomposition: `t * L = s + u` with `s : ℤ`, `|u| ≤ 1/2`.
A class `y = (ρ, Q)` (with `Q ∣ L`) and a multiplier `c = cc y` give the *constraint runner*
speed `c * (L / Q)`, phase `fract (-(c ρ / Q))`.  At `t * L = s + u` its position is
`c (s - ρ) / Q + c u / Q` modulo `ℤ` (`cls_dist`): this is the constraint-runner lemma.
A decoder runner has speed `k * L` and phase `φ k`; its position is `k u + φ k` modulo `ℤ` (`dec_pos`).

* `runners_yes`: a solution `x` of the class system gives the time `x / L` (u = 0).
* `runners_no`: if the classes cover `ℤ` and the decoder covers `{ρ ≤ dist1 u}`, every time has a runner
  closer than `δN` to `ℤ`.
-/

open Finset LonelyNP
open scoped Int

namespace ShiftedGap

/-- Solutions of the class system: `x` avoids every class. -/
def SolvesS (S : Finset (ℤ × ℕ)) (x : ℤ) : Prop := ∀ y ∈ S, ¬ x ≡ y.1 [ZMOD (y.2 : ℤ)]

/-- Decoder cover: every `u` with `ρ ≤ dist1 u` is killed at level `δ` by some decoder runner. -/
def DecCover (ks : Finset ℕ) (φ : ℕ → ℝ) (ρ δ : ℝ) : Prop :=
  ∀ u : ℝ, ρ ≤ dist1 u → ∃ k ∈ ks, dist1 ((k : ℝ) * u + φ k) < δ

/-- Speed of the constraint runner of a class. -/
def clsSpeed (L : ℕ) (cc : ℤ × ℕ → ℕ) (y : ℤ × ℕ) : ℕ := cc y * (L / y.2)

/-- Phase of the constraint runner of a class (canonical representative in `[0,1)`). -/
noncomputable def clsPhase (cc : ℤ × ℕ → ℕ) (y : ℤ × ℕ) : ℝ :=
  Int.fract (-((cc y : ℝ) * (y.1 : ℝ) / (y.2 : ℝ)))

/-- The constraint runner of a class. -/
noncomputable def clsRunner (L : ℕ) (cc : ℤ × ℕ → ℕ) (y : ℤ × ℕ) : ℕ × ℝ :=
  (clsSpeed L cc y, clsPhase cc y)

/-- The decoder runner of index `k`. -/
def decRunner (L : ℕ) (φ : ℕ → ℝ) (k : ℕ) : ℕ × ℝ := (k * L, φ k)

/-- The whole instance: constraint runners of the classes and decoder runners. -/
noncomputable def runners (L : ℕ) (cc : ℤ × ℕ → ℕ) (S : Finset (ℤ × ℕ)) (ks : Finset ℕ)
    (φ : ℕ → ℝ) : Finset (ℕ × ℝ) :=
  S.image (clsRunner L cc) ∪ ks.image (decRunner L φ)

lemma time_decomp (L : ℕ) (t : ℝ) : ∃ (s : ℤ) (u : ℝ), t * L = s + u ∧ |u| ≤ 1 / 2 :=
  ⟨round (t * L), t * L - round (t * L), by ring, abs_sub_round _⟩

/-- Position of a constraint runner. -/
lemma cls_pos (L : ℕ) (cc : ℤ × ℕ → ℕ) (y : ℤ × ℕ) (hQ : 0 < y.2) (hd : y.2 ∣ L) (t : ℝ) (s : ℤ)
    (u : ℝ) (htu : t * L = s + u) :
    t * ((clsSpeed L cc y : ℕ) : ℝ) + clsPhase cc y =
      ((cc y : ℝ) * ((s : ℝ) - y.1) / y.2 + (cc y : ℝ) * u / y.2)
        - ((⌊-((cc y : ℝ) * (y.1 : ℝ) / (y.2 : ℝ))⌋ : ℤ) : ℝ) := by
  have hq : (y.2 : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hc : ((L / y.2 : ℕ) : ℝ) = (L : ℝ) / y.2 := Nat.cast_div hd hq
  have key : t * ((cc y : ℝ) * ((L : ℝ) / y.2)) = (cc y : ℝ) * (t * L) / y.2 := by ring
  unfold clsSpeed clsPhase
  rw [Nat.cast_mul, hc, key, htu, ← Int.self_sub_floor]
  ring

lemma cls_dist (L : ℕ) (cc : ℤ × ℕ → ℕ) (y : ℤ × ℕ) (hQ : 0 < y.2) (hd : y.2 ∣ L) (t : ℝ) (s : ℤ)
    (u : ℝ) (htu : t * L = s + u) :
    dist1 (t * ((clsSpeed L cc y : ℕ) : ℝ) + clsPhase cc y) =
      dist1 ((cc y : ℝ) * ((s : ℝ) - y.1) / y.2 + (cc y : ℝ) * u / y.2) := by
  rw [cls_pos L cc y hQ hd t s u htu]
  exact dist1_sub_int _ _

/-- Position of a decoder runner. -/
lemma dec_pos (L : ℕ) (t : ℝ) (s : ℤ) (u : ℝ) (htu : t * L = s + u) (k : ℕ) (p : ℝ) :
    t * (((k * L : ℕ)) : ℝ) + p = (((k : ℤ) * s : ℤ) : ℝ) + ((k : ℝ) * u + p) := by
  have h1 : t * (((k * L : ℕ)) : ℝ) = (k : ℝ) * (t * L) := by push_cast; ring
  rw [h1, htu]
  push_cast
  ring

/-- Yes-case: a solution `x` of the class system, with the goodness hypotheses, gives a time at
level `dY` (the time `x / L`, i.e. `u = 0`). -/
theorem runners_yes (L : ℕ) (hL : 0 < L) (cc : ℤ × ℕ → ℕ) (S : Finset (ℤ × ℕ)) (ks : Finset ℕ)
    (φ : ℕ → ℝ) (dY : ℝ) (hS : ∀ y ∈ S, 0 < y.2 ∧ y.2 ∣ L) (x : ℤ)
    (hgood : ∀ y ∈ S, dY ≤ dist1 ((cc y : ℝ) * ((x : ℝ) - y.1) / y.2))
    (hφ : ∀ k ∈ ks, dY ≤ dist1 (φ k)) : LonelyR (runners L cc S ks φ) dY := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  refine ⟨(x : ℝ) / L, ?_⟩
  have htu : (x : ℝ) / L * L = (x : ℝ) + 0 := by rw [add_zero]; field_simp
  intro r hr
  rcases Finset.mem_union.1 hr with h | h
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨hQ, hQL⟩ := hS y hy
    have h2 : dist1 ((x : ℝ) / L * ((clsSpeed L cc y : ℕ) : ℝ) + clsPhase cc y) =
        dist1 ((cc y : ℝ) * ((x : ℝ) - y.1) / y.2) := by
      rw [cls_dist L cc y hQ hQL _ x 0 htu]
      congr 1
      ring
    show dY ≤ dist1 ((x : ℝ) / L * ((clsSpeed L cc y : ℕ) : ℝ) + clsPhase cc y)
    rw [h2]
    exact hgood y hy
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h
    show dY ≤ dist1 ((x : ℝ) / L * (((k * L : ℕ)) : ℝ) + φ k)
    rw [dec_pos L _ x 0 htu k (φ k), ShiftedHardness.dist1_int_add, mul_zero, zero_add]
    exact hφ k hk

/-- No-case: if the classes cover `ℤ` and the decoder covers `{ρ ≤ dist1 u}` at level `δN ≥ ρ`,
then no time keeps all runners at distance `≥ δN`. -/
theorem runners_no (L : ℕ) (hL : 0 < L) (cc : ℤ × ℕ → ℕ) (S : Finset (ℤ × ℕ)) (ks : Finset ℕ)
    (φ : ℕ → ℝ) (ρ δN : ℝ) (hS : ∀ y ∈ S, 0 < y.2 ∧ y.2 ∣ L ∧ cc y ≤ y.2)
    (hcov : ∀ x : ℤ, ∃ y ∈ S, x ≡ y.1 [ZMOD (y.2 : ℤ)])
    (hρ : ρ ≤ δN) (hdec : DecCover ks φ ρ δN) :
    ¬ LonelyR (runners L cc S ks φ) δN := by
  rintro ⟨t, ht⟩
  obtain ⟨s, u, htu, hu⟩ := time_decomp L t
  by_cases h : ρ ≤ dist1 u
  · obtain ⟨k, hk, hlt⟩ := hdec u h
    have h1 := ht (decRunner L φ k) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))
    have h1' : δN ≤ dist1 (t * (((k * L : ℕ)) : ℝ) + φ k) := h1
    rw [dec_pos L t s u htu k (φ k), ShiftedHardness.dist1_int_add] at h1'
    linarith
  · push_neg at h
    have hu' : dist1 u = |u| := dist1_of_abs_le hu
    obtain ⟨y, hy, hxy⟩ := hcov s
    obtain ⟨hQ, hQL, hc⟩ := hS y hy
    have h1 := ht (clsRunner L cc y) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy))
    have h1' : δN ≤ dist1 (t * ((clsSpeed L cc y : ℕ) : ℝ) + clsPhase cc y) := h1
    have hdvd : (y.2 : ℤ) ∣ s - y.1 := Int.modEq_iff_dvd.1 hxy.symm
    obtain ⟨m, hm⟩ := hdvd
    have hQr : (0 : ℝ) < y.2 := by exact_mod_cast hQ
    have hQne : (y.2 : ℝ) ≠ 0 := hQr.ne'
    have hm' : (s : ℝ) - y.1 = (y.2 : ℝ) * m := by exact_mod_cast hm
    have e1 : (cc y : ℝ) * ((s : ℝ) - y.1) / y.2 = ((((cc y : ℤ) * m : ℤ)) : ℝ) := by
      rw [hm']
      push_cast
      first
      | (field_simp; ring)
      | field_simp
    have h2 : dist1 (t * ((clsSpeed L cc y : ℕ) : ℝ) + clsPhase cc y) =
        dist1 ((cc y : ℝ) * u / y.2) := by
      rw [cls_dist L cc y hQ hQL t s u htu, e1, ShiftedHardness.dist1_int_add]
    have h3 : |(cc y : ℝ) * u / y.2| ≤ |u| := by
      rw [abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast, div_le_iff₀ hQr]
      have hc' : (cc y : ℝ) ≤ y.2 := by exact_mod_cast hc
      nlinarith [abs_nonneg u]
    have h4 := (dist1_le_abs _).trans h3
    linarith

end ShiftedGap

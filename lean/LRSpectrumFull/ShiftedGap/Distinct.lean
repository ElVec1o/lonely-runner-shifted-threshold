import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.ShiftedGap.Defs
import LRSpectrumFull.ShiftedGap.Runners

/-!
# Distinct speeds of the Theorem S1 instance

Seat LEAN_S1, 2026-12-26.  STATUS: written, NOT compiled.

For classes `y = (ρ, Q)` with `Q ∣ L`, `1 ≤ c < Q`, `gcd(c, Q) = 1`: equal speeds `c (L/Q) = c' (L/Q')`
force `Q = Q'` and `c = c'` (`speed_inj`; plain coprimality, no squarefree hypothesis needed).
Classes with the same `(Q, c)` and consistent residues give the same runner (the phase is canonical, `fract`).
Decoder speeds `k L` with `k ≥ 1` exceed every class speed (`< L`).
-/

open Finset LonelyNP
open scoped Int

namespace ShiftedGap

lemma phase_eq (cc : ℤ × ℕ → ℕ) (y y' : ℤ × ℕ) (hQpos : 0 < y.2) (hQ : y.2 = y'.2)
    (hc : cc y = cc y') (hcons : y.1 ≡ y'.1 [ZMOD (y.2 : ℤ)]) : clsPhase cc y = clsPhase cc y' := by
  unfold clsPhase
  rw [← hc, ← hQ]
  rw [Int.fract_eq_fract]
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.1 hcons
  have hQr : (y.2 : ℝ) ≠ 0 := by exact_mod_cast hQpos.ne'
  have hm' : (y'.1 : ℝ) = y.1 + y.2 * m := by
    exact_mod_cast (by linarith : y'.1 = y.1 + (y.2 : ℤ) * m)
  refine ⟨(cc y : ℤ) * m, ?_⟩
  rw [hm']
  push_cast
  first
  | (field_simp; ring)
  | field_simp

lemma speed_inj (L : ℕ) (hL : 0 < L) (cc : ℤ × ℕ → ℕ) (y y' : ℤ × ℕ) (hQ : 0 < y.2) (hQ' : 0 < y'.2)
    (hd : y.2 ∣ L) (hd' : y'.2 ∣ L) (hco : Nat.Coprime (cc y) y.2) (hco' : Nat.Coprime (cc y') y'.2)
    (h : clsSpeed L cc y = clsSpeed L cc y') : y.2 = y'.2 ∧ cc y = cc y' := by
  obtain ⟨a, ha⟩ := hd
  obtain ⟨a', ha'⟩ := hd'
  have e : L / y.2 = a := by rw [ha]; exact Nat.mul_div_cancel_left a hQ
  have e' : L / y'.2 = a' := by rw [ha']; exact Nat.mul_div_cancel_left a' hQ'
  unfold clsSpeed at h
  rw [e, e'] at h
  have key : cc y * y'.2 = cc y' * y.2 := by
    apply Nat.eq_of_mul_eq_mul_right hL
    calc cc y * y'.2 * L = cc y * y'.2 * (y.2 * a) := by rw [← ha]
      _ = y'.2 * y.2 * (cc y * a) := by ring
      _ = y'.2 * y.2 * (cc y' * a') := by rw [h]
      _ = cc y' * y.2 * (y'.2 * a') := by ring
      _ = cc y' * y.2 * L := by rw [← ha']
  have d1 : y.2 ∣ y'.2 := by
    have : y.2 ∣ cc y * y'.2 := by rw [key]; exact Dvd.intro_left _ rfl
    exact (Nat.Coprime.symm hco).dvd_of_dvd_mul_left this
  have d2 : y'.2 ∣ y.2 := by
    have : y'.2 ∣ cc y' * y.2 := by rw [← key]; exact Dvd.intro_left _ rfl
    exact (Nat.Coprime.symm hco').dvd_of_dvd_mul_left this
  have hQQ : y.2 = y'.2 := Nat.dvd_antisymm d1 d2
  refine ⟨hQQ, ?_⟩
  rw [← hQQ] at key
  exact Nat.eq_of_mul_eq_mul_right hQ key

lemma cls_speed_lt (L : ℕ) (hL : 0 < L) (cc : ℤ × ℕ → ℕ) (y : ℤ × ℕ) (hQ : 0 < y.2) (hd : y.2 ∣ L)
    (hc : cc y < y.2) : clsSpeed L cc y < L := by
  obtain ⟨a, ha⟩ := hd
  have e : L / y.2 = a := by rw [ha]; exact Nat.mul_div_cancel_left a hQ
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0, mul_zero] at ha; omega
    · exact h0
  unfold clsSpeed
  rw [e]
  have h1 : (cc y + 1) * a ≤ y.2 * a := Nat.mul_le_mul_right a hc
  nlinarith [h1, ha0, ha]

lemma cls_speed_pos (L : ℕ) (hL : 0 < L) (cc : ℤ × ℕ → ℕ) (y : ℤ × ℕ) (hQ : 0 < y.2) (hd : y.2 ∣ L)
    (hc : 1 ≤ cc y) : 0 < clsSpeed L cc y := by
  unfold clsSpeed
  exact Nat.mul_pos hc (Nat.div_pos (Nat.le_of_dvd hL hd) hQ)

theorem runners_distinct (L : ℕ) (hL : 0 < L) (cc : ℤ × ℕ → ℕ) (S : Finset (ℤ × ℕ)) (ks : Finset ℕ)
    (φ : ℕ → ℝ)
    (hS : ∀ y ∈ S, 0 < y.2 ∧ y.2 ∣ L ∧ 1 ≤ cc y ∧ cc y < y.2 ∧ Nat.Coprime (cc y) y.2)
    (hcons : ∀ y ∈ S, ∀ y' ∈ S, y.2 = y'.2 → cc y = cc y' → y.1 ≡ y'.1 [ZMOD (y.2 : ℤ)])
    (hks : ∀ k ∈ ks, 1 ≤ k) : DistinctSpeeds (runners L cc S ks φ) := by
  intro r hr r' hr' h
  rw [Finset.mem_coe] at hr hr'
  rcases Finset.mem_union.1 hr with h1 | h1 <;> rcases Finset.mem_union.1 hr' with h2 | h2
  · -- class / class
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 h2
    obtain ⟨hQ, hd, -, -, hco⟩ := hS y hy
    obtain ⟨hQ', hd', -, -, hco'⟩ := hS y' hy'
    have hh : clsSpeed L cc y = clsSpeed L cc y' := h
    obtain ⟨hq, hc⟩ := speed_inj L hL cc y y' hQ hQ' hd hd' hco hco' hh
    exact Prod.ext hh (phase_eq cc y y' hQ hq hc (hcons y hy y' hy' hq hc))
  · -- class / decoder
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h2
    obtain ⟨hQ, hd, -, hc, -⟩ := hS y hy
    have hlt := cls_speed_lt L hL cc y hQ hd hc
    have hh : clsSpeed L cc y = k * L := h
    have := Nat.mul_le_mul_right L (hks k hk)
    omega
  · -- decoder / class
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h2
    obtain ⟨hQ, hd, -, hc, -⟩ := hS y hy
    have hlt := cls_speed_lt L hL cc y hQ hd hc
    have hh : k * L = clsSpeed L cc y := h
    have := Nat.mul_le_mul_right L (hks k hk)
    omega
  · -- decoder / decoder
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 h2
    have hh : k * L = k' * L := h
    have := Nat.eq_of_mul_eq_mul_right hL hh
    subst this
    rfl

/-- Speeds are positive. -/
theorem runners_pos (L : ℕ) (hL : 0 < L) (cc : ℤ × ℕ → ℕ) (S : Finset (ℤ × ℕ)) (ks : Finset ℕ)
    (φ : ℕ → ℝ)
    (hS : ∀ y ∈ S, 0 < y.2 ∧ y.2 ∣ L ∧ 1 ≤ cc y) (hks : ∀ k ∈ ks, 1 ≤ k) :
    PosSpeeds (runners L cc S ks φ) := by
  intro r hr
  rcases Finset.mem_union.1 hr with h | h
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨hQ, hd, hc⟩ := hS y hy
    exact cls_speed_pos L hL cc y hQ hd hc
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h
    exact Nat.mul_pos (hks k hk) hL

/-- Size: at most `|S| + |ks|` runners. -/
theorem runners_card_le (L : ℕ) (cc : ℤ × ℕ → ℕ) (S : Finset (ℤ × ℕ)) (ks : Finset ℕ) (φ : ℕ → ℝ) :
    (runners L cc S ks φ).card ≤ S.card + ks.card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

/-- Size: every speed is below `Kmax * L` when the decoder indices are below `Kmax`. -/
theorem runners_speed_lt (L : ℕ) (hL : 0 < L) (cc : ℤ × ℕ → ℕ) (S : Finset (ℤ × ℕ)) (ks : Finset ℕ)
    (φ : ℕ → ℝ) (Kmax : ℕ) (hS : ∀ y ∈ S, 0 < y.2 ∧ y.2 ∣ L ∧ cc y < y.2) (hk1 : 1 ≤ Kmax)
    (hks : ∀ k ∈ ks, k < Kmax) : ∀ r ∈ runners L cc S ks φ, r.1 < Kmax * L := by
  intro r hr
  rcases Finset.mem_union.1 hr with h | h
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨hQ, hd, hc⟩ := hS y hy
    have h1 := cls_speed_lt L hL cc y hQ hd hc
    have h2 := Nat.mul_le_mul_right L hk1
    change clsSpeed L cc y < Kmax * L
    omega
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h
    change k * L < Kmax * L
    exact mul_lt_mul_of_pos_right (hks k hk) hL

end ShiftedGap

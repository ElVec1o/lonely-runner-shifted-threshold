import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.ShiftedHardness.ShiftPol
import LRSpectrumFull.ShiftedGap.Defs
import LRSpectrumFull.ShiftedGap.Runners

/-!
# Phase denominators (MISSING M2)

Seat LEAN_S1B, 2026-12-26.  STATUS: written, NOT compiled.

All phases of the instance `runners L cc S ks φ` are rationals with the common denominator `L * G`:

* `cls_phase_rat`: the phase of a constraint runner is `z / L` (`Q ∣ L`);
* `runners_phase_rat`: if every decoder phase is `j / G`, every phase of `runners` is `z / (L G)`.

The decoder phases are `j / G` with `G = 256 C` by `DecoderGrid.decoder_exists_grid`.  Together with
`runners_speed_lt` (speeds `< (8C + J) ∏ π i`) this is the bit-length statement of the report: speeds and
phases are rationals of height `exp(O(ν log ν))`.
-/

open Finset LonelyNP

namespace ShiftedGap

lemma cls_phase_rat (L : ℕ) (hL : 0 < L) (cc : ℤ × ℕ → ℕ) (y : ℤ × ℕ) (hQ : 0 < y.2)
    (hd : y.2 ∣ L) : ∃ z : ℤ, clsPhase cc y = (z : ℝ) / (L : ℝ) := by
  obtain ⟨m, hm⟩ := hd
  have hQr : (y.2 : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hLr : (L : ℝ) = (y.2 : ℝ) * (m : ℝ) := by exact_mod_cast hm
  have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hmr : (m : ℝ) ≠ 0 := by
    intro h0
    apply hLne
    rw [hLr, h0, mul_zero]
  refine ⟨-(((cc y : ℕ) : ℤ) * y.1 * (m : ℤ)) -
    ⌊-((cc y : ℝ) * (y.1 : ℝ) / (y.2 : ℝ))⌋ * (L : ℤ), ?_⟩
  unfold clsPhase
  rw [← Int.self_sub_floor]
  push_cast
  rw [hLr]
  first
  | (field_simp; ring)
  | field_simp

lemma runners_phase_rat (L G : ℕ) (hL : 0 < L) (hG : 0 < G) (cc : ℤ × ℕ → ℕ)
    (S : Finset (ℤ × ℕ)) (hS : ∀ y ∈ S, 0 < y.2 ∧ y.2 ∣ L) (ks : Finset ℕ) (φ : ℕ → ℝ)
    (hφ : ∀ k ∈ ks, ∃ j : ℕ, φ k = (j : ℝ) / G) :
    ∀ r ∈ runners L cc S ks φ, ∃ z : ℤ, r.2 = (z : ℝ) / ((L * G : ℕ) : ℝ) := by
  intro r hr
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hGr : (G : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  rcases Finset.mem_union.1 hr with h | h
  · obtain ⟨y, hy, hyr⟩ := Finset.mem_image.1 h
    have hyr' : clsRunner L cc y = r := hyr
    subst hyr'
    obtain ⟨z, hz⟩ := cls_phase_rat L hL cc y (hS y hy).1 (hS y hy).2
    refine ⟨z * (G : ℤ), ?_⟩
    show clsPhase cc y = _
    rw [hz]
    push_cast
    first
    | (rw [mul_div_mul_right _ _ hGr])
    | (field_simp; ring)
    | field_simp
  · obtain ⟨k, hk, hkr⟩ := Finset.mem_image.1 h
    have hkr' : decRunner L φ k = r := hkr
    subst hkr'
    obtain ⟨j, hj⟩ := hφ k hk
    refine ⟨(j : ℤ) * (L : ℤ), ?_⟩
    show φ k = _
    rw [hj]
    push_cast
    first
    | (field_simp; ring)
    | field_simp
    | (rw [mul_comm (L : ℝ) (G : ℝ), mul_div_mul_right _ _ hLr])

end ShiftedGap

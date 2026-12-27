import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.ShiftedHardness.ShiftPol
import LRSpectrumFull.ShiftedGap.Defs
import LRSpectrumFull.ShiftedGap.Runners
import LRSpectrumFull.ShiftedGap.GoodK
import LRSpectrumFull.ShiftedGap.Avoid
import LRSpectrumFull.ShiftedGap.FourPoints

/-!
# The decoder covering lemma (Lemma D of OPUS_NP2), existence form, WITH the grid statement

Seat LEAN_S1B, 2026-12-26 (copy of `Decoder.lean` of LEAN_S1 with one extra conjunct: every phase lies in
`(1/G) ℕ`; this is MISSING M2, decoder part, obtained without editing the existing file).
STATUS: written, NOT compiled.

For `C ≥ 2`, `K = 8C`, `G = 256 C`, `H = 32 C (K+J)` and `J ≥ 2K` satisfying the numerical condition
`(2H+1) (G-4)^(J/4) < G^(J/4)` there are phases `φ k` (`K ≤ k < K+J`, grid `(1/G)ℤ`) with

* `dist1 (φ k) ≥ 1/32` (so the yes side keeps the decoder runners at `≥ 1/32`), and
* `DecCover [K,K+J) φ (1/(32C)) (1/(32C))`.

Method (replacing the pessimistic-estimator derandomisation by pure existence):
cells `c = j/H` with `dist1 c ≥ ρ' = 1/(64C)` (at most `2H+1`); for a cell, at least `J/4` indices are good
(`many_good`); for a good index at least 4 allowed grid points kill the cell at level `1/(64C)`
(`four_points`); `exists_avoiding` gives a tuple covering all cells; a point `u` is within `1/(2H)` of a
cell, which costs `k/(2H) ≤ 1/(64C)` for `k < K+J`.
-/

open Finset LonelyNP

namespace ShiftedGap

theorem decoder_exists_grid (C K G H J : ℕ) (hC : 2 ≤ C) (hK : K = 8 * C) (hG : G = 256 * C)
    (hH : H = 32 * C * (K + J)) (hJ : 2 * K ≤ J)
    (hnum : (2 * H + 1) * (G - 4) ^ (J / 4) < G ^ (J / 4)) :
    ∃ φ : ℕ → ℝ, (∀ k : ℕ, ∃ j : ℕ, φ k = (j : ℝ) / G) ∧
      (∀ k ∈ Finset.Ico K (K + J), (1 : ℝ) / 32 ≤ dist1 (φ k)) ∧
      DecCover (Finset.Ico K (K + J)) φ (1 / (32 * (C : ℝ))) (1 / (32 * (C : ℝ))) := by
  have hCr : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hCpos : (0 : ℝ) < C := by linarith
  have hCne : (C : ℝ) ≠ 0 := hCpos.ne'
  have hGr : (G : ℝ) = 256 * C := by rw [hG]; push_cast; ring
  have hKr : (K : ℝ) = 8 * C := by rw [hK]; push_cast; ring
  have hG4 : 4 ≤ G := by omega
  have hGpos : (0 : ℝ) < G := by rw [hGr]; linarith
  have hKJ : 1 ≤ K + J := by omega
  have hKJ1 : (1 : ℝ) ≤ (K : ℝ) + J := by exact_mod_cast hKJ
  have hKJr : (0 : ℝ) < (K : ℝ) + J := by linarith
  have hHr : (H : ℝ) = 32 * C * ((K : ℝ) + J) := by rw [hH]; push_cast; ring
  have hHpos : (0 : ℝ) < H := by
    rw [hHr]; exact mul_pos (mul_pos (by norm_num) hCpos) hKJr
  have hH1 : (1 : ℝ) ≤ H := by
    have hmul : (2 : ℝ) * 1 ≤ C * ((K : ℝ) + J) := mul_le_mul hCr hKJ1 (by norm_num) hCpos.le
    rw [hHr]; nlinarith
  have hHne : (H : ℝ) ≠ 0 := hHpos.ne'
  have h4C : (1 : ℝ) / (32 * C) = 2 * (1 / (64 * C)) := by
    first
    | (field_simp; ring)
    | field_simp
  -- allowed set
  have hAle : (allowedSet G (1 / 32)).card ≤ G := by
    unfold allowedSet
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hApos : 0 < (allowedSet G (1 / 32)).card := by
    refine Finset.card_pos.2 ⟨128 * C, mem_allowedSet.2 ⟨by omega, ?_⟩⟩
    have e : ((128 * C : ℕ) : ℝ) / G = 1 / 2 := by
      rw [hGr]; push_cast
      first
      | (field_simp; ring)
      | field_simp
    have hd : dist1 ((1 : ℝ) / 2) = 1 / 2 := by
      have h := dist1_of_abs_le (z := (1 : ℝ) / 2) (by norm_num [abs_of_pos])
      rw [h]
      norm_num [abs_of_pos]
    rw [e, hd]
    norm_num
  -- cells
  obtain ⟨U, hU⟩ : ∃ U : Finset ℝ, U =
      ((Finset.Icc (-(H : ℤ)) (H : ℤ)).image (fun j : ℤ => (j : ℝ) / H)).filter
        (fun c : ℝ => 1 / (64 * (C : ℝ)) ≤ dist1 c) := ⟨_, rfl⟩
  have hmemU : ∀ c : ℝ, c ∈ U ↔
      (∃ j : ℤ, j ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) ∧ (j : ℝ) / H = c) ∧
        1 / (64 * (C : ℝ)) ≤ dist1 c := by
    intro c
    rw [hU, Finset.mem_filter, Finset.mem_image]
  have hUcard : U.card ≤ 2 * H + 1 := by
    rw [hU]
    refine (Finset.card_filter_le _ _).trans ?_
    refine Finset.card_image_le.trans ?_
    rw [Int.card_Icc]
    omega
  -- a covering tuple
  obtain ⟨φ', hφ'A, hφ'cov⟩ : ∃ φ' : Fin J → ℕ, (∀ i, φ' i ∈ allowedSet G (1 / 32)) ∧
      ∀ c ∈ U, ∃ i : Fin J,
        dist1 (((K + (i : ℕ) : ℕ) : ℝ) * c + (φ' i : ℝ) / G) < 1 / (64 * (C : ℝ)) := by
    refine exists_avoiding (allowedSet G (1 / 32)) U
      (fun (i : Fin J) (c : ℝ) (j : ℕ) =>
        dist1 (((K + (i : ℕ) : ℕ) : ℝ) * c + (j : ℝ) / G) < 1 / (64 * (C : ℝ)))
      (fun c => (Finset.univ : Finset (Fin J)).filter
        (fun i => ¬ dist1 (((K + (i : ℕ) : ℕ) : ℝ) * c) < 1 / 16))
      (J / 4) ?_ ?_ ?_
    · -- many good indices
      intro c hc
      have hρ'c : 1 / (64 * (C : ℝ)) ≤ dist1 c := ((hmemU c).1 hc).2
      have hK2 : 2 * (1 / 16 : ℝ) ≤ (K : ℝ) * (1 / (64 * (C : ℝ))) := by
        have e : (8 * (C : ℝ)) * (1 / (64 * C)) = 1 / 8 := by
          first
          | (field_simp; ring)
          | field_simp
        rw [hKr, e]; norm_num
      have hmg := many_good (1 / 16) (1 / (64 * (C : ℝ))) K J (by norm_num) (by norm_num)
        (div_pos one_pos (by linarith)) hK2 hJ c hρ'c K
      have h5 : ((Finset.univ : Finset (Fin J)).filter
          (fun i : Fin J => ¬ dist1 (((K + (i : ℕ) : ℕ) : ℝ) * c) < 1 / 16)).card =
          ((Finset.range J).filter
            (fun i => ¬ dist1 (((K + i : ℕ) : ℝ) * c) < 1 / 16)).card :=
        card_fin_filter J (fun i => ¬ dist1 (((K + i : ℕ) : ℝ) * c) < 1 / 16)
      show J / 4 ≤ ((Finset.univ : Finset (Fin J)).filter
          (fun i : Fin J => ¬ dist1 (((K + (i : ℕ) : ℕ) : ℝ) * c) < 1 / 16)).card
      rw [h5]
      omega
    · -- four covering grid points at a good index
      intro c hc i hi
      have hi' : ¬ dist1 (((K + (i : ℕ) : ℕ) : ℝ) * c) < 1 / 16 := (Finset.mem_filter.1 hi).2
      have hy : 2 * (1 / 32 : ℝ) ≤ dist1 (((K + (i : ℕ) : ℕ) : ℝ) * c) := by
        push_neg at hi'; linarith
      have e2G : 2 / (G : ℝ) = 1 / (128 * C) := by
        rw [hGr]
        first
        | (field_simp; ring)
        | field_simp
      have hθ : 2 / (G : ℝ) < 1 / (64 * (C : ℝ)) := by
        rw [e2G]
        exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
      have hdY : 2 / (G : ℝ) ≤ 1 / 32 := by
        rw [e2G]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      exact four_points G hG4 _ _ _ hθ hdY hy
    · -- the numerical condition
      rw [Fintype.card_fin]
      refine num_mono U.card (J / 4) J (allowedSet G (1 / 32)).card G (by omega) hAle hApos ?_
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hUcard) hnum
  -- extend the tuple to indices k
  obtain ⟨φ'', hφ''⟩ : ∃ φ'' : ℕ → ℕ, ∀ i : Fin J, φ'' (K + (i : ℕ)) = φ' i := by
    refine ⟨fun k => if h : k - K < J then φ' ⟨k - K, h⟩ else 0, fun i => ?_⟩
    have h : K + (i : ℕ) - K < J := by have := i.2; omega
    show (if h : K + (i : ℕ) - K < J then φ' ⟨K + (i : ℕ) - K, h⟩ else 0) = φ' i
    rw [dif_pos h]
    congr 1
    exact Fin.ext (by simp)
  refine ⟨fun k => ((φ'' k : ℕ) : ℝ) / G, fun k => ⟨φ'' k, rfl⟩, ?_, ?_⟩
  · intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
    have hlt : k - K < J := by omega
    have h1 : φ'' (K + (k - K)) = φ' ⟨k - K, hlt⟩ := hφ'' ⟨k - K, hlt⟩
    have hk' : K + (k - K) = k := by omega
    rw [hk'] at h1
    show (1 : ℝ) / 32 ≤ dist1 (((φ'' k : ℕ) : ℝ) / G)
    rw [h1]
    exact (mem_allowedSet.1 (hφ'A _)).2
  · intro u hu
    obtain ⟨u', hu'⟩ : ∃ u' : ℝ, u' = u - round u := ⟨_, rfl⟩
    have hu'abs : |u'| ≤ 1 / 2 := by rw [hu']; exact abs_sub_round u
    have hdu : dist1 u = |u'| := by rw [hu']; rfl
    have hu'dist : dist1 u' = |u'| := dist1_of_abs_le hu'abs
    have hρu' : 1 / (32 * (C : ℝ)) ≤ |u'| := by rw [← hdu]; exact hu
    obtain ⟨j, hj⟩ : ∃ j : ℤ, j = round ((H : ℝ) * u') := ⟨_, rfl⟩
    have hjerr : |(H : ℝ) * u' - j| ≤ 1 / 2 := by rw [hj]; exact abs_sub_round _
    have hcerr : |u' - (j : ℝ) / H| ≤ 1 / (2 * H) := by
      have e : u' - (j : ℝ) / H = ((H : ℝ) * u' - j) / H := by field_simp
      rw [e, abs_div, abs_of_pos hHpos]
      calc |(H : ℝ) * u' - j| / H ≤ (1 / 2) / H := div_le_div_of_nonneg_right hjerr hHpos.le
        _ = 1 / (2 * H) := by field_simp
    have hjb : |(j : ℝ)| ≤ H := by
      have h1 : |(H : ℝ) * u'| ≤ H / 2 := by
        rw [abs_mul, abs_of_pos hHpos]
        have := mul_le_mul_of_nonneg_left hu'abs hHpos.le
        linarith
      have h2 : |(j : ℝ)| ≤ |(H : ℝ) * u'| + |(H : ℝ) * u' - j| := by
        have := abs_sub_abs_le_abs_sub (j : ℝ) ((H : ℝ) * u')
        rw [abs_sub_comm] at this
        linarith
      linarith
    have hj1 : -(H : ℤ) ≤ j := by
      have := (abs_le.1 hjb).1
      exact_mod_cast this
    have hj2 : j ≤ (H : ℤ) := by
      have := (abs_le.1 hjb).2
      exact_mod_cast this
    have hρ'c : 1 / (64 * (C : ℝ)) ≤ dist1 ((j : ℝ) / H) := by
      have h1 := dist1_add_le ((j : ℝ) / H) (u' - (j : ℝ) / H)
      have e : (j : ℝ) / H + (u' - (j : ℝ) / H) = u' := by ring
      rw [e, hu'dist] at h1
      have h2 : dist1 (u' - (j : ℝ) / H) ≤ 1 / (2 * H) := (dist1_le_abs _).trans hcerr
      have h3 : 1 / (2 * (H : ℝ)) ≤ 1 / (64 * (C : ℝ)) := by
        apply one_div_le_one_div_of_le (by linarith)
        rw [hHr]
        nlinarith [mul_nonneg hCpos.le (sub_nonneg.2 hKJ1)]
      linarith
    have hcU : (j : ℝ) / H ∈ U :=
      (hmemU _).2 ⟨⟨j, Finset.mem_Icc.2 ⟨hj1, hj2⟩, rfl⟩, hρ'c⟩
    obtain ⟨i, hi⟩ := hφ'cov _ hcU
    refine ⟨K + (i : ℕ), Finset.mem_Ico.2 ⟨by omega, by have := i.2; omega⟩, ?_⟩
    show dist1 (((K + (i : ℕ) : ℕ) : ℝ) * u + ((φ'' (K + (i : ℕ)) : ℕ) : ℝ) / G) <
      1 / (32 * (C : ℝ))
    rw [hφ'' i]
    have e : ((K + (i : ℕ) : ℕ) : ℝ) * u + (φ' i : ℝ) / G =
        ((((K + (i : ℕ) : ℕ) : ℤ) * round u : ℤ) : ℝ) +
          (((K + (i : ℕ) : ℕ) : ℝ) * u' + (φ' i : ℝ) / G) := by
      rw [hu']; push_cast; ring
    rw [e, ShiftedHardness.dist1_int_add]
    have h1 := dist1_add_le (((K + (i : ℕ) : ℕ) : ℝ) * ((j : ℝ) / H) + (φ' i : ℝ) / G)
      (((K + (i : ℕ) : ℕ) : ℝ) * (u' - (j : ℝ) / H))
    have e2 : ((K + (i : ℕ) : ℕ) : ℝ) * ((j : ℝ) / H) + (φ' i : ℝ) / G +
        ((K + (i : ℕ) : ℕ) : ℝ) * (u' - (j : ℝ) / H) =
        ((K + (i : ℕ) : ℕ) : ℝ) * u' + (φ' i : ℝ) / G := by ring
    rw [e2] at h1
    have hkle : ((K + (i : ℕ) : ℕ) : ℝ) ≤ (K : ℝ) + J := by
      have hi2 : (i : ℕ) ≤ J := i.2.le
      have : ((i : ℕ) : ℝ) ≤ J := by exact_mod_cast hi2
      push_cast; linarith
    have h2 : dist1 (((K + (i : ℕ) : ℕ) : ℝ) * (u' - (j : ℝ) / H)) ≤ 1 / (64 * (C : ℝ)) := by
      refine (dist1_le_abs _).trans ?_
      rw [abs_mul, Nat.abs_cast]
      calc ((K + (i : ℕ) : ℕ) : ℝ) * |u' - (j : ℝ) / H| ≤ ((K : ℝ) + J) * (1 / (2 * H)) :=
            mul_le_mul hkle hcerr (abs_nonneg _) hKJr.le
        _ = 1 / (64 * (C : ℝ)) := by
            rw [hHr]
            have hne : ((K : ℝ) + J) ≠ 0 := hKJr.ne'
            first
            | (field_simp; ring)
            | field_simp
    linarith

end ShiftedGap

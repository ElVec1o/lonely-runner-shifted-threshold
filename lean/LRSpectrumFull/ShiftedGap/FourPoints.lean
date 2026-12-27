import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.ShiftedHardness.ShiftPol
import LRSpectrumFull.ShiftedGap.Defs

/-!
# Four grid points near a target (Lemma D, step (iii))

Seat LEAN_S1, 2026-12-26.  STATUS: written, NOT compiled.

Grid `{j / G : 0 ≤ j < G}`, allowed set `A = {j : dY ≤ dist1 (j/G)}`.  If `dist1 y ≥ 2 dY`, `2/G < θ` and
`2/G ≤ dY`, then at least four `j ∈ A` satisfy `dist1 (y + j/G) < θ`: the integers `n ∈ [a-1, a+2]`,
`a = ⌊-G y⌋`, reduced mod `G`.
-/

open Finset LonelyNP

namespace ShiftedGap

/-- Allowed phases of the decoder: grid points at distance `≥ dY` from `ℤ`. -/
noncomputable def allowedSet (G : ℕ) (dY : ℝ) : Finset ℕ :=
  (Finset.range G).filter (fun j : ℕ => dY ≤ dist1 ((j : ℝ) / G))

lemma mem_allowedSet {G : ℕ} {dY : ℝ} {j : ℕ} : j ∈ allowedSet G dY ↔ j < G ∧ dY ≤ dist1 ((j : ℝ) / G) := by
  unfold allowedSet
  rw [Finset.mem_filter, Finset.mem_range]

lemma four_points (G : ℕ) (hG : 4 ≤ G) (y θ dY : ℝ) (hθ : 2 / (G : ℝ) < θ)
    (hdY : 2 / (G : ℝ) ≤ dY) (hy : 2 * dY ≤ dist1 y) :
    4 ≤ ((allowedSet G dY).filter (fun j : ℕ => dist1 (y + (j : ℝ) / G) < θ)).card := by
  have hGpos : (0 : ℝ) < G := by exact_mod_cast (by omega : 0 < G)
  have hGne : (G : ℝ) ≠ 0 := hGpos.ne'
  have hGz : (0 : ℤ) < G := by exact_mod_cast (by omega : 0 < G)
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = ⌊-(G : ℝ) * y⌋ := ⟨_, rfl⟩
  have ha1 : (a : ℝ) ≤ -(G : ℝ) * y := by rw [ha]; exact Int.floor_le _
  have ha2 : -(G : ℝ) * y < a + 1 := by rw [ha]; exact Int.lt_floor_add_one _
  -- closeness of the four integers
  have hclose : ∀ n : ℤ, a - 1 ≤ n → n ≤ a + 2 → |(n : ℝ) / G + y| ≤ 2 / G := by
    intro n hn1 hn2
    have h1 : (a : ℝ) - 1 ≤ n := by exact_mod_cast hn1
    have h2 : (n : ℝ) ≤ a + 2 := by exact_mod_cast hn2
    have e : (n : ℝ) / G + y = ((n : ℝ) + G * y) / G := by field_simp
    rw [e, abs_div, abs_of_pos hGpos]
    apply div_le_div_of_nonneg_right _ hGpos.le
    rw [abs_le]
    constructor <;> nlinarith
  -- properties of the reduced point
  have hpt : ∀ n : ℤ, a - 1 ≤ n → n ≤ a + 2 →
      (n % (G : ℤ)).toNat ∈ (allowedSet G dY).filter (fun j : ℕ => dist1 (y + (j : ℝ) / G) < θ) := by
    intro n hn1 hn2
    have hmod0 : 0 ≤ n % (G : ℤ) := Int.emod_nonneg n hGz.ne'
    have hmodlt : n % (G : ℤ) < G := Int.emod_lt_of_pos n hGz
    have hjZ : (((n % (G : ℤ)).toNat : ℕ) : ℤ) = n % (G : ℤ) := Int.toNat_of_nonneg hmod0
    have hjR : (((n % (G : ℤ)).toNat : ℕ) : ℝ) = ((n % (G : ℤ) : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, hjZ]
    have hdiv : (n : ℝ) = G * ((n / (G : ℤ) : ℤ) : ℝ) + ((n % (G : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast (Int.ediv_add_emod n G).symm
    have hq : (n : ℝ) / G = ((n / (G : ℤ) : ℤ) : ℝ) + (((n % (G : ℤ)).toNat : ℕ) : ℝ) / G := by
      rw [hjR]
      field_simp
      linarith [hdiv]
    have hq' : (((n % (G : ℤ)).toNat : ℕ) : ℝ) / G = (n : ℝ) / G - ((n / (G : ℤ) : ℤ) : ℝ) := by
      linarith [hq]
    have hcl := hclose n hn1 hn2
    have hd1 : dist1 (y + (((n % (G : ℤ)).toNat : ℕ) : ℝ) / G) = dist1 (y + (n : ℝ) / G) := by
      have e : y + (((n % (G : ℤ)).toNat : ℕ) : ℝ) / G =
          (y + (n : ℝ) / G) - ((n / (G : ℤ) : ℤ) : ℝ) := by rw [hq']; ring
      rw [e]
      exact dist1_sub_int _ _
    have hd2 : dist1 ((((n % (G : ℤ)).toNat : ℕ) : ℝ) / G) = dist1 ((n : ℝ) / G) := by
      rw [hq']
      exact dist1_sub_int _ _
    have hyn : dist1 (y + (n : ℝ) / G) ≤ 2 / G := by
      refine (dist1_le_abs (y + (n : ℝ) / G)).trans ?_
      rw [add_comm]
      exact hcl
    have hdn : dY ≤ dist1 ((n : ℝ) / G) := by
      have := dist1_sub_le (y + (n : ℝ) / G) ((n : ℝ) / G)
      have e : y + (n : ℝ) / G - (n : ℝ) / G = y := by ring
      rw [e] at this
      linarith
    refine Finset.mem_filter.2 ⟨mem_allowedSet.2 ⟨?_, ?_⟩, ?_⟩
    · have : (((n % (G : ℤ)).toNat : ℕ) : ℤ) < G := by rw [hjZ]; exact hmodlt
      exact_mod_cast this
    · rw [hd2]; exact hdn
    · rw [hd1]; linarith
  have hinj : Set.InjOn (fun n : ℤ => (n % (G : ℤ)).toNat) (Finset.Icc (a - 1) (a + 2) : Set ℤ) := by
    intro n hn n' hn' h
    have h' : (n % (G : ℤ)).toNat = (n' % (G : ℤ)).toNat := h
    rw [Finset.mem_coe, Finset.mem_Icc] at hn hn'
    have h0 : 0 ≤ n % (G : ℤ) := Int.emod_nonneg n hGz.ne'
    have h0' : 0 ≤ n' % (G : ℤ) := Int.emod_nonneg n' hGz.ne'
    have h1 : n % (G : ℤ) = n' % (G : ℤ) := by
      have := congrArg (fun m : ℕ => (m : ℤ)) h'
      simpa [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h0'] using this
    have h1' : Int.ModEq (G : ℤ) n n' := h1
    have hdvd : (G : ℤ) ∣ n' - n := Int.modEq_iff_dvd.1 h1'
    have hG' : (4 : ℤ) ≤ G := by exact_mod_cast hG
    have habs : |n' - n| < G := by
      rw [abs_lt]; constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd hdvd habs
    omega
  have hcard : ((Finset.Icc (a - 1) (a + 2)).image (fun n : ℤ => (n % (G : ℤ)).toNat)).card = 4 := by
    rw [Finset.card_image_of_injOn hinj, Int.card_Icc]
    omega
  have hsub : (Finset.Icc (a - 1) (a + 2)).image (fun n : ℤ => (n % (G : ℤ)).toNat) ⊆
      (allowedSet G dY).filter (fun j : ℕ => dist1 (y + (j : ℝ) / G) < θ) := by
    intro j hj
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.1 hn
    exact hpt n hn1 hn2
  calc 4 = _ := hcard.symm
    _ ≤ _ := Finset.card_le_card hsub

end ShiftedGap

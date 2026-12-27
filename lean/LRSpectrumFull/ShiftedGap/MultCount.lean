import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.ShiftedHardness.ShiftPol
import LRSpectrumFull.ShiftedGap.Defs
import LRSpectrumFull.ShiftedGap.GoodK

/-!
# Counting lemmas for the multiplier existence (MISSING M1, part 1)

Seat LEAN_S1B, 2026-12-26.  STATUS: written, NOT compiled.

Everything here is about the number of `c` with `dist1 (n(c) / Q) < 1/32`, `n(c) = c d + s`:

* `dist1_div_add_mul`, `dist1_int_div_mod`: `dist1 (n / Q)` depends on `n` modulo `Q`.
* `dist1_lt_iff_nat`, `card_bad_res`: among the residues `w < Q`, at most `2 ((Q-1)/32) + 1` have
  `dist1 (w / Q) < 1/32`.
* `card_bad_affine`: if `A d' + B Q' = 1` then at most `g (2 ((Q'-1)/32) + 1)` of the `c < g Q'`
  have `dist1 ((c d' + s) / Q') < 1/32` (fibres of `c ↦ c mod Q'` have size `g`, and `r ↦ r d' + s` is
  injective modulo `Q'`).
* `card_bad_prime`: the case `g = 1`, `Q' = p` prime, `p ∤ m`.
* `card_bad_clause`: for `p ∣ Q`, `p` prime `≥ 37`, `p ∤ d`: `148 · #{c < Q : dist1 (c d / Q) < 1/32} ≤ 13 Q`
  (bad fraction `≤ 13/148 = 0.0878`; the report has `1/16 + 1/37 = 0.0895`).
* `card_multiples`, `card_nonunit`: non-units modulo `Q = a b e` are at most `3 Q / 37`.
-/

open Finset LonelyNP
open scoped Classical

namespace ShiftedGap

/-- Shifting the numerator by a multiple of the denominator does not change `dist1`. -/
lemma dist1_div_add_mul (n k : ℤ) (Q : ℕ) (hQ : 0 < Q) :
    dist1 ((((n + (Q : ℤ) * k : ℤ)) : ℝ) / Q) = dist1 ((n : ℝ) / Q) := by
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have e : (((n + (Q : ℤ) * k : ℤ)) : ℝ) / Q = (n : ℝ) / Q + (k : ℝ) := by
    push_cast
    first
    | (field_simp; ring)
    | field_simp
    | (rw [add_div, mul_div_cancel_left₀ _ hQ'])
  rw [e]
  exact dist1_add_int _ _

lemma dist1_int_div_mod (a : ℤ) (Q : ℕ) (hQ : 0 < Q) :
    dist1 ((a : ℝ) / Q) = dist1 ((((a % (Q : ℤ) : ℤ)) : ℝ) / Q) := by
  have h := Int.emod_add_mul_ediv a (Q : ℤ)
  have := dist1_div_add_mul (a % (Q : ℤ)) (a / (Q : ℤ)) Q hQ
  rw [h] at this
  exact this

/-- For `w < Q`: `dist1 (w / Q) < 1/32` iff `32 w < Q` or `31 Q < 32 w`. -/
lemma dist1_lt_iff_nat (w Q : ℕ) (hQ : 0 < Q) (hw : w < Q) :
    dist1 ((w : ℝ) / Q) < 1 / 32 ↔ (32 * w < Q ∨ 31 * Q < 32 * w) := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h0 : 0 ≤ (w : ℝ) / Q := div_nonneg (Nat.cast_nonneg _) hQr.le
  have h1 : (w : ℝ) / Q < 1 := by
    rw [div_lt_one hQr]; exact_mod_cast hw
  have hf : Int.fract ((w : ℝ) / Q) = (w : ℝ) / Q := Int.fract_eq_self.2 ⟨h0, h1⟩
  have e1 : (w : ℝ) / Q < 1 / 32 ↔ 32 * w < Q := by
    rw [div_lt_iff₀ hQr]
    constructor
    · intro h
      have : ((32 * w : ℕ) : ℝ) < (Q : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · intro h
      have : ((32 * w : ℕ) : ℝ) < (Q : ℝ) := by exact_mod_cast h
      push_cast at this; linarith
  have e2 : 1 - (w : ℝ) / Q < 1 / 32 ↔ 31 * Q < 32 * w := by
    constructor
    · intro h
      have h3 : (31 / 32 : ℝ) < (w : ℝ) / Q := by linarith
      rw [lt_div_iff₀ hQr] at h3
      have : ((31 * Q : ℕ) : ℝ) < ((32 * w : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · intro h
      have : ((31 * Q : ℕ) : ℝ) < ((32 * w : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this
      have h3 : (31 / 32 : ℝ) < (w : ℝ) / Q := by rw [lt_div_iff₀ hQr]; linarith
      linarith
  rw [dist1_eq_min, hf, min_lt_iff]
  exact or_congr e1 e2

/-- At most `2 ((Q-1)/32) + 1` residues `w < Q` are within `1/32` of `0` modulo `Q`. -/
lemma card_bad_res (Q : ℕ) (hQ : 0 < Q) :
    ((Finset.range Q).filter (fun w : ℕ => dist1 ((w : ℝ) / Q) < 1 / 32)).card ≤
      2 * ((Q - 1) / 32) + 1 := by
  have hsub : (Finset.range Q).filter (fun w : ℕ => dist1 ((w : ℝ) / Q) < 1 / 32) ⊆
      Finset.range ((Q - 1) / 32 + 1) ∪
        (Finset.range ((Q - 1) / 32)).image (fun s => Q - 1 - s) := by
    intro w hw
    rw [Finset.mem_filter, Finset.mem_range] at hw
    obtain ⟨hwQ, hd⟩ := hw
    rcases (dist1_lt_iff_nat w Q hQ hwQ).1 hd with h | h
    · apply Finset.mem_union_left
      rw [Finset.mem_range]; omega
    · apply Finset.mem_union_right
      rw [Finset.mem_image]
      refine ⟨Q - 1 - w, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · show Q - 1 - (Q - 1 - w) = w
        omega
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (Finset.range ((Q - 1) / 32 + 1))
    ((Finset.range ((Q - 1) / 32)).image (fun s => Q - 1 - s))
  have h3 : (Finset.range ((Q - 1) / 32 + 1)).card = (Q - 1) / 32 + 1 := Finset.card_range _
  have h4 : ((Finset.range ((Q - 1) / 32)).image (fun s => Q - 1 - s)).card ≤ (Q - 1) / 32 :=
    Finset.card_image_le.trans (by rw [Finset.card_range])
  omega

lemma toNat_mod_dist (a : ℤ) (Q : ℕ) (hQ : 0 < Q) :
    (a % (Q : ℤ)).toNat < Q ∧
    dist1 (((a % (Q : ℤ)).toNat : ℝ) / Q) = dist1 ((a : ℝ) / Q) := by
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ
  have h0 : 0 ≤ a % (Q : ℤ) := Int.emod_nonneg _ hQz.ne'
  have h1 : a % (Q : ℤ) < Q := Int.emod_lt_of_pos _ hQz
  have hc : (((a % (Q : ℤ)).toNat : ℕ) : ℤ) = a % (Q : ℤ) := Int.toNat_of_nonneg h0
  refine ⟨?_, ?_⟩
  · have : (((a % (Q : ℤ)).toNat : ℕ) : ℤ) < (Q : ℤ) := by rw [hc]; exact h1
    exact_mod_cast this
  · rw [dist1_int_div_mod a Q hQ]
    have : (((a % (Q : ℤ)).toNat : ℕ) : ℝ) = (((a % (Q : ℤ) : ℤ)) : ℝ) := by
      first
      | exact_mod_cast hc
      | (have := congrArg (fun z : ℤ => (z : ℝ)) hc; simpa using this)
    rw [this]

/-- The core count.  `c ↦ c d' + s` modulo `Q'`, with `d'` invertible modulo `Q'` (Bézout data `A, B`),
and `c` ranging over `[0, g Q')`. -/
lemma card_bad_affine (Q' g : ℕ) (d' s A B : ℤ) (hQ' : 0 < Q') (hg : 0 < g)
    (hb : A * d' + B * (Q' : ℤ) = 1) :
    ((Finset.range (g * Q')).filter
      (fun c : ℕ => dist1 ((((c : ℤ) * d' + s : ℤ) : ℝ) / Q') < 1 / 32)).card ≤
      g * (2 * ((Q' - 1) / 32) + 1) := by
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (Finset.range (g * Q')).filter
      (fun c : ℕ => dist1 ((((c : ℤ) * d' + s : ℤ) : ℝ) / Q') < 1 / 32) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (Finset.range Q').filter
      (fun r : ℕ => dist1 ((((r : ℤ) * d' + s : ℤ) : ℝ) / Q') < 1 / 32) := ⟨_, rfl⟩
  rw [← hS]
  have hmemS : ∀ c, c ∈ S ↔ c < g * Q' ∧
      dist1 ((((c : ℤ) * d' + s : ℤ) : ℝ) / Q') < 1 / 32 := by
    intro c; rw [hS, Finset.mem_filter, Finset.mem_range]
  have hmemT : ∀ r, r ∈ T ↔ r < Q' ∧
      dist1 ((((r : ℤ) * d' + s : ℤ) : ℝ) / Q') < 1 / 32 := by
    intro r; rw [hT, Finset.mem_filter, Finset.mem_range]
  have hQz : (0 : ℤ) < Q' := by exact_mod_cast hQ'
  -- reduction of `c` modulo `Q'`
  have hred : ∀ c : ℕ, dist1 ((((c : ℤ) * d' + s : ℤ) : ℝ) / Q') =
      dist1 (((((c % Q' : ℕ) : ℤ) * d' + s : ℤ) : ℝ) / Q') := by
    intro c
    have hc : (c : ℤ) = ((c % Q' : ℕ) : ℤ) + (Q' : ℤ) * ((c / Q' : ℕ) : ℤ) := by
      have := Nat.mod_add_div c Q'
      exact_mod_cast this.symm
    have e : (c : ℤ) * d' + s =
        (((c % Q' : ℕ) : ℤ) * d' + s) + (Q' : ℤ) * (((c / Q' : ℕ) : ℤ) * d') := by
      linear_combination d' * hc
    have := dist1_div_add_mul (((c % Q' : ℕ) : ℤ) * d' + s) (((c / Q' : ℕ) : ℤ) * d') Q' hQ'
    rw [← e] at this
    exact this
  have hmaps : ∀ c ∈ S, c % Q' ∈ T := by
    intro c hc
    obtain ⟨_, hc2⟩ := (hmemS c).1 hc
    rw [hmemT]
    exact ⟨Nat.mod_lt _ hQ', by rw [← hred c]; exact hc2⟩
  have hfib : ∀ r ∈ T, (S.filter (fun c => c % Q' = r)).card ≤ g := by
    intro r hr
    have hsub : S.filter (fun c => c % Q' = r) ⊆ (Finset.range g).image (fun j => r + Q' * j) := by
      intro c hc
      rw [Finset.mem_filter] at hc
      obtain ⟨hcS, hcr⟩ := hc
      have hc1 : c < g * Q' := ((hmemS c).1 hcS).1
      rw [Finset.mem_image]
      refine ⟨c / Q', ?_, ?_⟩
      · rw [Finset.mem_range]
        first
        | exact (Nat.div_lt_iff_lt_mul hQ').2 hc1
        | exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc1)
      · show r + Q' * (c / Q') = c
        rw [← hcr]
        exact Nat.mod_add_div c Q'
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
  have h3 : S.card ≤ g * T.card :=
    Finset.card_le_mul_card_image_of_maps_to (f := fun c : ℕ => c % Q') hmaps g hfib
  -- |T| is at most the number of bad residues
  have hT' : T.card ≤ 2 * ((Q' - 1) / 32) + 1 := by
    obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℕ, ∀ r, φ r = (((r : ℤ) * d' + s) % (Q' : ℤ)).toNat :=
      ⟨_, fun _ => rfl⟩
    have hinj : Set.InjOn φ (T : Set ℕ) := by
      intro r hr r' hr' hrr
      have hr1 : r < Q' := ((hmemT r).1 (Finset.mem_coe.1 hr)).1
      have hr1' : r' < Q' := ((hmemT r').1 (Finset.mem_coe.1 hr')).1
      have e1 : ((φ r : ℕ) : ℤ) = ((r : ℤ) * d' + s) % (Q' : ℤ) := by
        rw [hφ r]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ hQz.ne')
      have e2 : ((φ r' : ℕ) : ℤ) = ((r' : ℤ) * d' + s) % (Q' : ℤ) := by
        rw [hφ r']; exact Int.toNat_of_nonneg (Int.emod_nonneg _ hQz.ne')
      have hmod : ((r : ℤ) * d' + s) % (Q' : ℤ) = ((r' : ℤ) * d' + s) % (Q' : ℤ) := by
        rw [← e1, ← e2, hrr]
      have hdvd : (Q' : ℤ) ∣ ((r' : ℤ) * d' + s) - ((r : ℤ) * d' + s) :=
        (Int.modEq_iff_dvd).1 hmod
      have hdvd2 : (Q' : ℤ) ∣ ((r' : ℤ) - r) * d' := by
        have e : ((r' : ℤ) * d' + s) - ((r : ℤ) * d' + s) = ((r' : ℤ) - r) * d' := by ring
        rwa [e] at hdvd
      obtain ⟨k, hk⟩ := hdvd2
      have hdiv : (Q' : ℤ) ∣ (r' : ℤ) - r :=
        ⟨A * k + B * ((r' : ℤ) - r), by linear_combination A * hk - ((r' : ℤ) - r) * hb⟩
      have h0 := Int.eq_zero_of_abs_lt_dvd hdiv (by rw [abs_lt]; constructor <;> omega)
      omega
    have himg : T.image φ ⊆ (Finset.range Q').filter
        (fun w : ℕ => dist1 ((w : ℝ) / Q') < 1 / 32) := by
      intro w hw
      obtain ⟨r, hr, hrw⟩ := Finset.mem_image.1 hw
      have hrw' : φ r = w := hrw
      subst hrw'
      have hr' := (hmemT r).1 hr
      obtain ⟨hlt, hdist⟩ := toNat_mod_dist ((r : ℤ) * d' + s) Q' hQ'
      rw [hφ r, Finset.mem_filter, Finset.mem_range]
      exact ⟨hlt, by rw [hdist]; exact hr'.2⟩
    have h1 := Finset.card_image_of_injOn hinj
    have h2 := Finset.card_le_card himg
    have h4 := card_bad_res Q' hQ'
    omega
  calc S.card ≤ g * T.card := h3
    _ ≤ g * (2 * ((Q' - 1) / 32) + 1) := Nat.mul_le_mul_left g hT'

/-- Bézout data for a prime that does not divide `m`. -/
lemma bezout_prime (p : ℕ) (hp : p.Prime) (m : ℤ) (hm : ¬ (p : ℤ) ∣ m) :
    ∃ A B : ℤ, A * m + B * (p : ℤ) = 1 := by
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hc : IsCoprime (p : ℤ) m := by
    first
    | exact (Irreducible.coprime_iff_not_dvd hpr.irreducible).2 hm
    | exact (Prime.coprime_iff_not_dvd hpr).2 hm
  obtain ⟨u, v, h⟩ := hc
  exact ⟨v, u, by linear_combination h⟩

/-- The prime case (`g = 1`). -/
lemma card_bad_prime (p : ℕ) (hp : p.Prime) (m s : ℤ) (hm : ¬ (p : ℤ) ∣ m) :
    ((Finset.range p).filter (fun u : ℕ => dist1 ((((u : ℤ) * m + s : ℤ) : ℝ) / p) < 1 / 32)).card ≤
      2 * ((p - 1) / 32) + 1 := by
  obtain ⟨A, B, hb⟩ := bezout_prime p hp m hm
  have := card_bad_affine p 1 m s A B hp.pos one_pos hb
  simpa only [one_mul] using this

/-- The clause case: `p ∣ Q`, `p ∤ d`.  Bad fraction at most `13/148`. -/
lemma card_bad_clause (Q : ℕ) (d : ℤ) (p : ℕ) (hp : p.Prime) (hp37 : 37 ≤ p) (hpQ : p ∣ Q)
    (hQ : 0 < Q) (hpd : ¬ (p : ℤ) ∣ d) :
    148 * ((Finset.range Q).filter
      (fun c : ℕ => dist1 ((((c : ℤ) * d : ℤ) : ℝ) / Q) < 1 / 32)).card ≤ 13 * Q := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = Int.gcd d (Q : ℤ) := ⟨_, rfl⟩
  have hgd : (g : ℤ) ∣ d := by
    rw [hg]
    first
    | exact Int.gcd_dvd_left d (Q : ℤ)
    | exact Int.gcd_dvd_left
  have hgQ : (g : ℤ) ∣ (Q : ℤ) := by
    rw [hg]
    first
    | exact Int.gcd_dvd_right d (Q : ℤ)
    | exact Int.gcd_dvd_right
  have hgQn : g ∣ Q := Int.natCast_dvd_natCast.1 hgQ
  have hgpos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · exfalso
      rw [h0] at hgQ
      have : Q = 0 := by simpa using hgQ
      omega
    · exact h0
  obtain ⟨Q', hQ'eq⟩ := hgQn
  obtain ⟨d', hd'⟩ := hgd
  have hQ'pos : 0 < Q' := by
    rcases Nat.eq_zero_or_pos Q' with h0 | h0
    · rw [h0, mul_zero] at hQ'eq; omega
    · exact h0
  have hQz : (Q : ℤ) = (g : ℤ) * (Q' : ℤ) := by exact_mod_cast hQ'eq
  have hbez : (g : ℤ) = d * Int.gcdA d (Q : ℤ) + (Q : ℤ) * Int.gcdB d (Q : ℤ) := by
    rw [hg]; exact Int.gcd_eq_gcd_ab d (Q : ℤ)
  have hgz : (g : ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
  have h1 : (g : ℤ) * (Int.gcdA d (Q : ℤ) * d' + Int.gcdB d (Q : ℤ) * (Q' : ℤ)) = (g : ℤ) * 1 := by
    linear_combination (-1 : ℤ) * hbez - Int.gcdA d (Q : ℤ) * hd' - Int.gcdB d (Q : ℤ) * hQz
  have hb : Int.gcdA d (Q : ℤ) * d' + Int.gcdB d (Q : ℤ) * (Q' : ℤ) = 1 :=
    mul_left_cancel₀ hgz h1
  -- p does not divide g, hence p divides Q', hence 37 g ≤ Q
  have hpg : ¬ p ∣ g := by
    intro h
    apply hpd
    have h' : (p : ℤ) ∣ (g : ℤ) := Int.natCast_dvd_natCast.2 h
    have hgd' : (g : ℤ) ∣ d := ⟨d', hd'⟩
    exact h'.trans hgd'
  have hpQ' : p ∣ Q' := by
    have : p ∣ g * Q' := by rw [← hQ'eq]; exact hpQ
    rcases (Nat.Prime.dvd_mul hp).1 this with h | h
    · exact absurd h hpg
    · exact h
  have hpQle : p ≤ Q' := Nat.le_of_dvd hQ'pos hpQ'
  have h37g : 37 * g ≤ Q := by
    calc 37 * g ≤ Q' * g := Nat.mul_le_mul_right g (hp37.trans hpQle)
      _ = Q := by rw [hQ'eq]; ring
  -- change of variables
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hgpos.ne'
  have e : ∀ c : ℕ, ((((c : ℤ) * d : ℤ)) : ℝ) / Q = ((((c : ℤ) * d' : ℤ)) : ℝ) / Q' := by
    intro c
    have h1 : ((((c : ℤ) * d : ℤ)) : ℝ) = (g : ℝ) * ((((c : ℤ) * d' : ℤ)) : ℝ) := by
      rw [hd']; push_cast; ring
    have h2 : (Q : ℝ) = (g : ℝ) * (Q' : ℝ) := by exact_mod_cast hQ'eq
    rw [h1, h2, mul_div_mul_left _ _ hgR]
  have hfil : (Finset.range Q).filter
      (fun c : ℕ => dist1 ((((c : ℤ) * d : ℤ) : ℝ) / Q) < 1 / 32) =
      (Finset.range (g * Q')).filter
        (fun c : ℕ => dist1 ((((c : ℤ) * d' + 0 : ℤ) : ℝ) / Q') < 1 / 32) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_range]
    rw [e c, hQ'eq]
    simp
  have hcnt := card_bad_affine Q' g d' 0 (Int.gcdA d (Q : ℤ)) (Int.gcdB d (Q : ℤ)) hQ'pos hgpos hb
  rw [← hfil] at hcnt
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (Q' - 1) / 32 := ⟨_, rfl⟩
  rw [← hm] at hcnt
  have hnum1 : 16 * (2 * m + 1) ≤ Q' + 15 := by omega
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = g * (2 * m + 1) := ⟨_, rfl⟩
  have hX16 : 16 * X ≤ Q + 15 * g := by
    rw [hX]
    calc 16 * (g * (2 * m + 1)) = g * (16 * (2 * m + 1)) := by ring
      _ ≤ g * (Q' + 15) := Nat.mul_le_mul_left g hnum1
      _ = Q + 15 * g := by rw [hQ'eq]; ring
  rw [← hX] at hcnt
  linarith

/-- Number of multiples of `p` below `p m`. -/
lemma card_multiples (p m : ℕ) (hp : 0 < p) :
    ((Finset.range (p * m)).filter (fun c : ℕ => p ∣ c)).card ≤ m := by
  have hsub : (Finset.range (p * m)).filter (fun c : ℕ => p ∣ c) ⊆
      (Finset.range m).image (fun j => p * j) := by
    intro c hc
    rw [Finset.mem_filter, Finset.mem_range] at hc
    obtain ⟨hc1, k, hk⟩ := hc
    rw [Finset.mem_image]
    refine ⟨k, ?_, hk.symm⟩
    rw [Finset.mem_range]
    rw [hk] at hc1
    first
    | exact Nat.lt_of_mul_lt_mul_left hc1
    | exact lt_of_mul_lt_mul_left hc1 (Nat.zero_le p)
    | nlinarith
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))

/-- Non-units modulo `Q = a b e` (three primes `≥ 37`): `37 · #nonunits ≤ 3 Q`. -/
lemma card_nonunit (Q a b e : ℕ) (hQ : Q = a * b * e) (ha : a.Prime) (hb : b.Prime) (he : e.Prime)
    (ha37 : 37 ≤ a) (hb37 : 37 ≤ b) (he37 : 37 ≤ e) :
    37 * ((Finset.range Q).filter (fun c : ℕ => ¬ Nat.Coprime c Q)).card ≤ 3 * Q := by
  have hsub : (Finset.range Q).filter (fun c : ℕ => ¬ Nat.Coprime c Q) ⊆
      ((Finset.range (a * (b * e))).filter (fun c : ℕ => a ∣ c) ∪
        (Finset.range (b * (a * e))).filter (fun c : ℕ => b ∣ c)) ∪
        (Finset.range (e * (a * b))).filter (fun c : ℕ => e ∣ c) := by
    intro c hc
    rw [Finset.mem_filter, Finset.mem_range] at hc
    obtain ⟨hcQ, hnc⟩ := hc
    have h3 : a ∣ c ∨ b ∣ c ∨ e ∣ c := by
      by_contra hcon
      push_neg at hcon
      apply hnc
      have h1 : Nat.Coprime c a := ((Nat.Prime.coprime_iff_not_dvd ha).2 hcon.1).symm
      have h2 : Nat.Coprime c b := ((Nat.Prime.coprime_iff_not_dvd hb).2 hcon.2.1).symm
      have h3 : Nat.Coprime c e := ((Nat.Prime.coprime_iff_not_dvd he).2 hcon.2.2).symm
      rw [hQ]
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right h1 h2) h3
    have hcQ' : c < a * b * e := by rw [← hQ]; exact hcQ
    rcases h3 with h | h | h
    · apply Finset.mem_union_left; apply Finset.mem_union_left
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, h⟩
      have : a * (b * e) = a * b * e := by ring
      rw [this]; exact hcQ'
    · apply Finset.mem_union_left; apply Finset.mem_union_right
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, h⟩
      have : b * (a * e) = a * b * e := by ring
      rw [this]; exact hcQ'
    · apply Finset.mem_union_right
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, h⟩
      have : e * (a * b) = a * b * e := by ring
      rw [this]; exact hcQ'
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le
    ((Finset.range (a * (b * e))).filter (fun c : ℕ => a ∣ c) ∪
        (Finset.range (b * (a * e))).filter (fun c : ℕ => b ∣ c))
    ((Finset.range (e * (a * b))).filter (fun c : ℕ => e ∣ c))
  have hc3 := Finset.card_union_le
    ((Finset.range (a * (b * e))).filter (fun c : ℕ => a ∣ c))
    ((Finset.range (b * (a * e))).filter (fun c : ℕ => b ∣ c))
  have hA := card_multiples a (b * e) ha.pos
  have hB := card_multiples b (a * e) hb.pos
  have hE := card_multiples e (a * b) he.pos
  have hA37 : 37 * (b * e) ≤ Q := by
    have h := Nat.mul_le_mul_right (b * e) ha37
    have h' : a * (b * e) = Q := by rw [hQ]; ring
    first
    | omega
    | linarith
  have hB37 : 37 * (a * e) ≤ Q := by
    have h := Nat.mul_le_mul_right (a * e) hb37
    have h' : b * (a * e) = Q := by rw [hQ]; ring
    first
    | omega
    | linarith
  have hE37 : 37 * (a * b) ≤ Q := by
    have h := Nat.mul_le_mul_right (a * b) he37
    have h' : e * (a * b) = Q := by rw [hQ]; ring
    first
    | omega
    | linarith
  first
  | omega
  | linarith

end ShiftedGap

import Mathlib
import LRSpectrumFull.LonelyNP

/-!
# Shifted lonely runners with rational shifts: the endpoint lemma

A runner is a triple `(v, a, b)`: speed `v`, starting position `a / b` (rational, `b > 0`).  A list `l` of
runners is `δ`-lonely when some real time `t` has `δ ≤ dist1 (t * v + a / b)` for every runner.

`s_endpoint` (shifted analogue of `LonelyNP.lonely_endpoint`): if `l` is nonempty, all `v, b` positive and
`l` is `δ`-lonely (`δ > 0`), then there are a runner `x` and a NATURAL `k ≤ 2 v + a` with `a / b ≤ k + δ`
such that the time `(k + δ - a/b) / v` is good for every runner.  The natural number `k` is the witness
used by the NP verifier (`Member.lean`).

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  A continuous-integration build of this file is pending (see the repository README).
-/

open LonelyNP Finset

namespace ShiftedNP

/-- A runner: speed `v`, starting position `a / b`. -/
abbrev Run := ℕ × ℕ × ℕ

/-- The starting position `a / b` of a runner. -/
noncomputable def shiftOf (x : Run) : ℝ := (x.2.1 : ℝ) / x.2.2

/-- `l` is `δ`-lonely: some time keeps every shifted runner at distance `≥ δ` from `ℤ`. -/
def SLonely (l : List Run) (δ : ℝ) : Prop :=
  ∃ t : ℝ, ∀ x ∈ l, δ ≤ dist1 (t * x.1 + shiftOf x)

lemma shiftOf_nonneg (x : Run) : 0 ≤ shiftOf x := by unfold shiftOf; positivity

lemma shiftOf_le (x : Run) (hb : 0 < x.2.2) : shiftOf x ≤ x.2.1 := by
  unfold shiftOf
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h1 : (1 : ℝ) ≤ x.2.2 := by exact_mod_cast hb
  have h2 : (0 : ℝ) ≤ x.2.1 := Nat.cast_nonneg _
  nlinarith

theorem s_endpoint (l : List Run) (hne : l ≠ []) (hpos : ∀ x ∈ l, 0 < x.1 ∧ 0 < x.2.2)
    {δ : ℝ} (hδ : 0 < δ) (h : SLonely l δ) :
    ∃ x ∈ l, ∃ k : ℕ, k ≤ 2 * x.1 + x.2.1 ∧ shiftOf x ≤ k + δ ∧
      ∀ y ∈ l, δ ≤ dist1 ((((k : ℝ) + δ - shiftOf x) / x.1) * y.1 + shiftOf y) := by
  classical
  obtain ⟨t0, ht0⟩ := h
  set t1 := Int.fract t0 with ht1def
  have ht1_0 : 0 ≤ t1 := Int.fract_nonneg t0
  have ht1_1 : t1 < 1 := Int.fract_lt_one t0
  have ht1 : ∀ y ∈ l, δ ≤ dist1 (t1 * y.1 + shiftOf y) := by
    intro y hy
    have e : t1 * y.1 + shiftOf y =
        (t0 * y.1 + shiftOf y) + ((-(⌊t0⌋ * (y.1 : ℤ)) : ℤ) : ℝ) := by
      rw [ht1def, ← Int.self_sub_floor]; push_cast; ring
    rw [e, dist1_add_int]; exact ht0 y hy
  have key : ∀ y ∈ l, ∃ k : ℕ, k ≤ y.1 + y.2.1 ∧ (k : ℝ) ≤ t1 * y.1 + shiftOf y ∧
      t1 * y.1 + shiftOf y < k + 1 ∧ δ ≤ t1 * y.1 + shiftOf y - k ∧
      t1 * y.1 + shiftOf y - k ≤ 1 - δ ∧ shiftOf y - 1 < k := by
    intro y hy
    obtain ⟨hv, hb⟩ := hpos y hy
    have hvr : (0 : ℝ) < y.1 := by exact_mod_cast hv
    have hs0 := shiftOf_nonneg y
    have hsle := shiftOf_le y hb
    have hnn : 0 ≤ t1 * y.1 + shiftOf y := by positivity
    have hfl := Nat.floor_le hnn
    have hlt := Nat.lt_floor_add_one (t1 * y.1 + shiftOf y)
    generalize ⌊t1 * y.1 + shiftOf y⌋₊ = k at hfl hlt
    have hd := (le_dist1_iff δ _).1 (ht1 y hy)
    rw [fract_of_nat_le k hfl hlt] at hd
    have hx : t1 * y.1 < y.1 := mul_lt_of_lt_one_left hvr ht1_1
    have hk : (k : ℝ) < y.1 + y.2.1 := by linarith
    have hk' : k < y.1 + y.2.1 := by exact_mod_cast hk
    refine ⟨k, by omega, hfl, hlt, hd.1, hd.2, ?_⟩
    have : 0 ≤ t1 * y.1 := by positivity
    linarith
  let C : Finset ℝ := (l.toFinset.biUnion fun y => (Finset.range (y.1 + y.2.1 + 1)).image
      fun k : ℕ => ((k : ℝ) + δ - shiftOf y) / y.1).filter (fun c => c ≤ t1)
  obtain ⟨y0, hy0⟩ : ∃ y0, y0 ∈ l := List.exists_mem_of_ne_nil l hne
  have hcand : ∀ y ∈ l, ∀ k : ℕ, k ≤ y.1 + y.2.1 → ((k : ℝ) + δ - shiftOf y) / y.1 ≤ t1 →
      ((k : ℝ) + δ - shiftOf y) / y.1 ∈ C := by
    intro y hy k hk hle
    simp only [C, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
      List.mem_toFinset]
    exact ⟨⟨y, hy, k, by omega, rfl⟩, hle⟩
  have hle_of : ∀ y ∈ l, ∀ k : ℕ, (k : ℝ) + δ ≤ t1 * y.1 + shiftOf y →
      ((k : ℝ) + δ - shiftOf y) / y.1 ≤ t1 := by
    intro y hy k hk
    have hvr : (0 : ℝ) < y.1 := by exact_mod_cast (hpos y hy).1
    rw [div_le_iff₀ hvr]; linarith
  obtain ⟨k0, hk0a, hk0b, hk0c, hk0d, hk0e, hk0f⟩ := key y0 hy0
  have hcm0 : ((k0 : ℝ) + δ - shiftOf y0) / y0.1 ∈ C :=
    hcand y0 hy0 k0 hk0a (hle_of y0 hy0 k0 (by linarith))
  have hne' : C.Nonempty := ⟨_, hcm0⟩
  have hcC : C.max' hne' ∈ C := C.max'_mem hne'
  generalize hc : C.max' hne' = c at hcC
  have hmax : ∀ x ∈ C, x ≤ c := by intro x hx; rw [← hc]; exact C.le_max' _ hx
  simp only [C, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
    List.mem_toFinset] at hcC
  obtain ⟨⟨y, hy, k, hk, hcs⟩, hct⟩ := hcC
  -- lower bound: c > -1
  have hv0 : (0 : ℝ) < y0.1 := by exact_mod_cast (hpos y0 hy0).1
  have hv01 : (1 : ℝ) ≤ y0.1 := by exact_mod_cast (hpos y0 hy0).1
  have hc_ge : ((k0 : ℝ) + δ - shiftOf y0) / y0.1 ≤ c := hmax _ hcm0
  have hc_gt : -1 < ((k0 : ℝ) + δ - shiftOf y0) / y0.1 := by
    rw [lt_div_iff₀ hv0]; linarith
  have hcgt : -1 < c := lt_of_lt_of_le hc_gt hc_ge
  have hvy : (0 : ℝ) < y.1 := by exact_mod_cast (hpos y hy).1
  have hcy : c * y.1 = (k : ℝ) + δ - shiftOf y := by rw [← hcs]; field_simp
  have hpos' : 0 < (c + 1) * y.1 := mul_pos (by linarith) hvy
  refine ⟨y, hy, k + y.1, by omega, ?_, fun w hw => ?_⟩
  · push_cast; nlinarith
  · have hT : (((((k + y.1 : ℕ) : ℝ) + δ - shiftOf y) / y.1)) = c + 1 := by
      push_cast
      rw [div_eq_iff hvy.ne']
      nlinarith
    rw [hT]
    obtain ⟨sw, hsw1, hsw2, hsw3, hsw4, hsw5, hsw6⟩ := key w hw
    have hvw : (0 : ℝ) < w.1 := by exact_mod_cast (hpos w hw).1
    have hlw : ((sw : ℝ) + δ - shiftOf w) / w.1 ≤ c :=
      hmax _ (hcand w hw sw hsw1 (hle_of w hw sw (by linarith)))
    have h1 : (sw : ℝ) + δ - shiftOf w ≤ c * w.1 := by
      rw [div_le_iff₀ hvw] at hlw; exact hlw
    have h2 : c * w.1 ≤ t1 * w.1 := by nlinarith
    have e : (c + 1) * w.1 + shiftOf w = (c * w.1 + shiftOf w) + (((w.1 : ℤ)) : ℝ) := by
      push_cast; ring
    rw [e, dist1_add_int, le_dist1_iff, fract_of_nat_le sw (by linarith) (by linarith)]
    constructor <;> linarith

end ShiftedNP

import LRSpectrumFull.ShiftedNP.Endpoint
import LRSpectrumFull.CxNP

/-!
# The shifted problem SHLONELY and its Boolean verifier

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  A continuous-integration build of this file is pending (see the repository README).

* `SInst = List Run × ℕ × ℕ`: runners `(v, a, b)` (speed `v`, starting position `a/b`) and a threshold `p/q`.
* `SHLONELY`: the instance has distinct positive speeds, positive denominators, `q > 0`, and is `p/q`-lonely.
* `checkS`: the integer verifier; witness is one natural number `k`.  `checkS_sound`, `checkS_complete`
  (with the bound `k ≤ 2 v + a` for some runner of the instance).

The integer test: for the time `T = (k + p/q - a/b) / v` and a runner `(w, a', b')`,
`T w + a'/b' = X / D` with `X = N0 w b' + a' q b v`, `N0 = k q b + p b - a q`, `D = q b v b'`;
`δ ≤ dist1 (X/D)` iff `p D ≤ q (X mod D) ≤ (q-p) D`.
-/

open LonelyNP LonelyCx

namespace ShiftedNP

/-- Instances: runners and a threshold `p / q`. -/
abbrev SInst := List Run × ℕ × ℕ

/-- Distinct positive speeds, positive denominators. -/
def WFR (l : List Run) : Prop := (l.map (fun x => x.1)).Nodup ∧ ∀ x ∈ l, 0 < x.1 ∧ 0 < x.2.2

/-- **SHLONELY**: shifted lonely runner decision problem with an explicit rational threshold. -/
def SHLONELY : Set SInst :=
  {x | WFR x.1 ∧ 0 < x.2.2 ∧ SLonely x.1 ((x.2.1 : ℝ) / x.2.2)}

/-- The fixed-threshold problem `1/(n+1)` (`n` = number of runners). -/
def SHLONELY1 : Set (List Run) := {l | ((l, 1, l.length + 1) : SInst) ∈ SHLONELY}

/-! ## The integer test -/

def dTest (p q X D : ℕ) : Bool :=
  decide (p * D ≤ q * (X % D)) && decide (q * (X % D) ≤ (q - p) * D)

lemma dTest_iff (p q X D : ℕ) (hp : p ≤ q) (hq : 0 < q) (hD : 0 < D) :
    dTest p q X D = true ↔ (p : ℝ) / q ≤ dist1 ((X : ℝ) / D) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hrD : X % D < D := Nat.mod_lt _ hD
  have hfr : Int.fract ((X : ℝ) / D) = ((X % D : ℕ) : ℝ) / D := by
    have hdiv : (X : ℝ) = ((X % D : ℕ) : ℝ) + D * ((X / D : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div X D).symm
    have e : ∀ r k : ℝ, (X : ℝ) = r + D * k → (X : ℝ) / D = r / D + k := by
      intro r k h; rw [h]; field_simp
    rw [e _ _ hdiv, Int.fract_add_natCast]
    exact Int.fract_eq_self.2 ⟨by positivity, by rw [div_lt_one hDr]; exact_mod_cast hrD⟩
  rw [le_dist1_iff, hfr]
  unfold dTest
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hpq' : ((q - p : ℕ) : ℝ) = (q : ℝ) - p := by rw [Nat.cast_sub hp]
  have A : (p : ℝ) / q ≤ ((X % D : ℕ) : ℝ) / D ↔ (p : ℝ) * D ≤ q * ((X % D : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hqr hDr]; constructor <;> intro h <;> linarith
  have B : ((X % D : ℕ) : ℝ) / D ≤ 1 - (p : ℝ) / q ↔
      (q : ℝ) * ((X % D : ℕ) : ℝ) ≤ ((q : ℝ) - p) * D := by
    have : 1 - (p : ℝ) / q = ((q : ℝ) - p) / q := by field_simp
    rw [this, div_le_div_iff₀ hDr hqr]; constructor <;> intro h <;> linarith
  rw [A, B, ← hpq']
  norm_cast

/-- The test of runner `y` at the time `(k + p/q - a/b)/v` of runner `x = (v, a, b)`. -/
def rtest (p q k : ℕ) (x y : Run) : Bool :=
  dTest p q ((k * q * x.2.2 + p * x.2.2 - x.2.1 * q) * y.1 * y.2.2 + y.2.1 * q * x.2.2 * x.1 * 1)
    (q * x.2.2 * x.1 * y.2.2)

lemma rtest_iff (p q k : ℕ) (x y : Run) (hp : p ≤ q) (hq : 0 < q) (hv : 0 < x.1) (hb : 0 < x.2.2)
    (hb' : 0 < y.2.2) (h : x.2.1 * q ≤ k * q * x.2.2 + p * x.2.2) :
    rtest p q k x y = true ↔
      (p : ℝ) / q ≤ dist1 ((((k : ℝ) + p / q - shiftOf x) / x.1) * y.1 + shiftOf y) := by
  have hD : 0 < q * x.2.2 * x.1 * y.2.2 := by positivity
  unfold rtest
  rw [dTest_iff p q _ _ hp hq hD]
  have hN : (((k * q * x.2.2 + p * x.2.2 - x.2.1 * q : ℕ)) : ℝ) =
      (k : ℝ) * q * x.2.2 + p * x.2.2 - x.2.1 * q := by
    rw [Nat.cast_sub h]; push_cast; ring
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hvr : (0 : ℝ) < x.1 := by exact_mod_cast hv
  have hbr : (0 : ℝ) < x.2.2 := by exact_mod_cast hb
  have hbr' : (0 : ℝ) < y.2.2 := by exact_mod_cast hb'
  have e : ((((k : ℝ) + p / q - shiftOf x) / x.1) * y.1 + shiftOf y) =
      (((((k * q * x.2.2 + p * x.2.2 - x.2.1 * q : ℕ) * y.1 * y.2.2 +
        y.2.1 * q * x.2.2 * x.1 * 1 : ℕ)) : ℝ)) / ((q * x.2.2 * x.1 * y.2.2 : ℕ) : ℝ) := by
    unfold shiftOf
    push_cast at hN ⊢
    rw [hN]
    field_simp
  rw [e]

/-! ## The verifier -/

def wfRB (l : List Run) : Bool := wfVB (l.map (fun x => x.1)) && l.all fun x => decide (0 < x.2.2)

lemma wfRB_iff (l : List Run) : wfRB l = true ↔ WFR l := by
  unfold wfRB WFR
  rw [Bool.and_eq_true, wfVB_iff, List.all_eq_true]
  unfold WFV
  simp only [decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun x hx => ⟨h2 _ ⟨x, hx, rfl⟩, h3 x hx⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by rintro _ ⟨x, hx, rfl⟩; exact (h2 x hx).1⟩, fun x hx => (h2 x hx).2⟩

/-- `checkS ((l, p, q), k)`. -/
def checkS (z : SInst × ℕ) : Bool :=
  wfRB z.1.1 && decide (1 ≤ z.1.2.2) &&
    (decide (z.1.1.length = 0) || decide (z.1.2.1 = 0) ||
      (decide (2 * z.1.2.1 ≤ z.1.2.2) &&
        z.1.1.any fun x => decide (x.2.1 * z.1.2.2 ≤ z.2 * z.1.2.2 * x.2.2 + z.1.2.1 * x.2.2) &&
          z.1.1.all fun y => rtest z.1.2.1 z.1.2.2 z.2 x y))

theorem slonely_zero (l : List Run) (q : ℕ) : SLonely l (((0 : ℕ) : ℝ) / q) :=
  ⟨0, fun x _ => by simpa using dist1_nonneg _⟩

theorem checkS_sound (x : SInst) (k : ℕ) (h : checkS (x, k) = true) : x ∈ SHLONELY := by
  obtain ⟨l, p, q⟩ := x
  simp only [checkS, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.all_eq_true] at h
  obtain ⟨⟨hwf, hq⟩, h⟩ := h
  have hwf' := (wfRB_iff l).1 hwf
  refine ⟨hwf', hq, ?_⟩
  rcases h with (h | h) | ⟨h2, x, hx, hxk, hall⟩
  · have : l = [] := List.length_eq_zero_iff.1 h
    subst this
    exact ⟨0, by simp⟩
  · subst h
    exact slonely_zero _ _
  · have hqpos : 0 < q := hq
    have hpq : p ≤ q := by omega
    refine ⟨(((k : ℝ) + p / q - shiftOf x) / x.1), fun y hy => ?_⟩
    have hrt := hall y hy
    exact (rtest_iff p q k x y hpq hqpos (hwf'.2 x hx).1 (hwf'.2 x hx).2 (hwf'.2 y hy).2 hxk).1 hrt

theorem checkS_complete (x : SInst) (hx : x ∈ SHLONELY) :
    ∃ k : ℕ, (k = 0 ∨ ∃ r ∈ x.1, k ≤ 2 * r.1 + r.2.1) ∧ checkS (x, k) = true := by
  obtain ⟨l, p, q⟩ := x
  obtain ⟨hwf, hq, hlon⟩ := hx
  have hw : wfRB l = true := (wfRB_iff l).2 hwf
  have hq1 : 1 ≤ q := hq
  by_cases hl : l = []
  · refine ⟨0, Or.inl rfl, ?_⟩
    subst hl; simp [checkS, hw, hq1]
  by_cases hp0 : p = 0
  · refine ⟨0, Or.inl rfl, ?_⟩
    simp [checkS, hw, hq1, hp0]
  have hp : 0 < p := Nat.pos_of_ne_zero hp0
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hpr : (0 : ℝ) < (p : ℝ) / q := by positivity
  obtain ⟨y0, hy0⟩ : ∃ y0, y0 ∈ l := List.exists_mem_of_ne_nil l hl
  have h2 : 2 * p ≤ q := by
    obtain ⟨t, ht⟩ := hlon
    have h1 := (ht y0 hy0).trans (dist1_le_half _)
    rw [div_le_iff₀ hqr] at h1
    have : (2 * p : ℝ) ≤ q := by linarith
    exact_mod_cast this
  obtain ⟨r, hr, k, hk, hs, hall⟩ := s_endpoint l hl hwf.2 hpr hlon
  refine ⟨k, Or.inr ⟨r, hr, hk⟩, ?_⟩
  have hpq : p ≤ q := by omega
  have hrs : r.2.1 * q ≤ k * q * r.2.2 + p * r.2.2 := by
    have hbr : (0 : ℝ) < r.2.2 := by exact_mod_cast (hwf.2 r hr).2
    unfold shiftOf at hs
    rw [div_le_iff₀ hbr] at hs
    have e : ((k : ℝ) + p / q) * r.2.2 = ((k * q * r.2.2 + p * r.2.2 : ℕ) : ℝ) / q := by
      push_cast; field_simp
    have h3 : (r.2.1 : ℝ) * q ≤ ((k * q * r.2.2 + p * r.2.2 : ℕ) : ℝ) := by
      have := hs
      rw [show ((k : ℝ) + p / q) * r.2.2 = _ from e, le_div_iff₀ hqr] at this
      exact this
    exact_mod_cast h3
  have hcheck : ∀ y ∈ l, rtest p q k r y = true := fun y hy =>
    (rtest_iff p q k r y hpq hq (hwf.2 r hr).1 (hwf.2 r hr).2 (hwf.2 y hy).2 hrs).2 (hall y hy)
  simp only [checkS, hw, hq1, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.all_eq_true, true_and, h2]
  refine Or.inr ⟨r, hr, hrs, hcheck⟩

end ShiftedNP

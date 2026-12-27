import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.ShiftedHardness.ShiftPol

/-!
# Shifted gap problem: definitions (Theorem S1, OPUS_NP2)

Seat LEAN_S1, 2026-12-26.  STATUS: written, NOT compiled.

A shifted instance is a finite set `R : Finset (ℕ × ℝ)` of (speed, phase) pairs.  `LonelyR R δ` says that
some real time keeps every runner at distance `≥ δ` from `ℤ`.  Distinctness of the speeds is a separate
predicate (`DistinctSpeeds`); under it `R` is the same as a pair `(V, s)` of `ShiftedHardness.LonelyS`
(`lonelyS_iff`), so `IsMLS` statements transfer.

Promise problem (Theorem S1): `GapYes R dY := LonelyR R dY`, `GapNo R dN := ¬ LonelyR R dN`
(equivalently `ML(R) < dN`, `ml_lt_of_no`).  `GapWitness dY dN P n R` packages one reduction output:
well formed, at most `n` runners, `P → GapYes`, `¬ P → GapNo`.
-/

open Finset LonelyNP
open scoped Int

namespace ShiftedGap

/-! ### Instances with phases -/

/-- Some time keeps all runners of `R` at distance at least `δ` from `ℤ`. -/
def LonelyR (R : Finset (ℕ × ℝ)) (δ : ℝ) : Prop :=
  ∃ t : ℝ, ∀ r ∈ R, δ ≤ dist1 (t * (r.1 : ℝ) + r.2)

lemma LonelyR.mono {R : Finset (ℕ × ℝ)} {δ δ' : ℝ} (h : LonelyR R δ) (hδ : δ' ≤ δ) : LonelyR R δ' := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun r hr => hδ.trans (ht r hr)⟩

/-- Distinct speeds. -/
def DistinctSpeeds (R : Finset (ℕ × ℝ)) : Prop := Set.InjOn Prod.fst (R : Set (ℕ × ℝ))

/-- Positive speeds. -/
def PosSpeeds (R : Finset (ℕ × ℝ)) : Prop := ∀ r ∈ R, 0 < r.1

/-- Well formed: positive and pairwise distinct speeds. -/
def WellFormed (R : Finset (ℕ × ℝ)) : Prop := PosSpeeds R ∧ DistinctSpeeds R

/-- The set of speeds. -/
abbrev speedsOf (R : Finset (ℕ × ℝ)) : Finset ℕ := R.image Prod.fst

/-- The phase function attached to the speeds (arbitrary where the speed is absent). -/
noncomputable def phaseOf (R : Finset (ℕ × ℝ)) (v : ℕ) : ℝ :=
  if h : ∃ r ∈ R, r.1 = v then (Classical.choose h).2 else 0

lemma phaseOf_eq {R : Finset (ℕ × ℝ)} (hd : DistinctSpeeds R) {r : ℕ × ℝ} (hr : r ∈ R) :
    phaseOf R r.1 = r.2 := by
  have h : ∃ r' ∈ R, r'.1 = r.1 := ⟨r, hr, rfl⟩
  unfold phaseOf
  rw [dif_pos h]
  have hs := Classical.choose_spec h
  have := hd (Finset.mem_coe.2 hs.1) (Finset.mem_coe.2 hr) hs.2
  rw [this]

/-- Bridge to the `(V, s)` form of `ShiftedHardness`. -/
lemma lonelyS_iff {R : Finset (ℕ × ℝ)} (hd : DistinctSpeeds R) (δ : ℝ) :
    ShiftedHardness.LonelyS (speedsOf R) (phaseOf R) δ ↔ LonelyR R δ := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, fun r hr => ?_⟩
    have := ht r.1 (Finset.mem_image_of_mem _ hr)
    rwa [phaseOf_eq hd hr] at this
  · rintro ⟨t, ht⟩
    refine ⟨t, fun v hv => ?_⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hv
    rw [phaseOf_eq hd hr]
    exact ht r hr

/-! ### The gap problem -/

/-- Yes-instance at level `dY`. -/
def GapYes (R : Finset (ℕ × ℝ)) (dY : ℝ) : Prop := LonelyR R dY

/-- No-instance at level `dN` (every time has a runner closer than `dN` to `ℤ`; i.e. `ML < dN`). -/
def GapNo (R : Finset (ℕ × ℝ)) (dN : ℝ) : Prop := ¬ LonelyR R dN

lemma gap_exclusive {R : Finset (ℕ × ℝ)} {dY dN : ℝ} (h : dN ≤ dY) : GapYes R dY → ¬ GapNo R dN :=
  fun hy hn => hn (hy.mono h)

/-- One output of a gap reduction from the property `P` (e.g. satisfiability of a formula). -/
structure GapWitness (dY dN : ℝ) (P : Prop) (n : ℕ) (R : Finset (ℕ × ℝ)) : Prop where
  wf : WellFormed R
  card_le : R.card ≤ n
  yes : P → GapYes R dY
  no : ¬ P → GapNo R dN

/-- If `ML ≥ ...`: the maximal loneliness is at least `dY` on yes-instances. -/
lemma ml_ge_of_yes {R : Finset (ℕ × ℝ)} (hd : DistinctSpeeds R) {m dY : ℝ}
    (hm : ShiftedHardness.IsMLS (speedsOf R) (phaseOf R) m) (h : GapYes R dY) : dY ≤ m := by
  by_contra hlt
  push_neg at hlt
  exact hm.2 dY hlt ((lonelyS_iff hd dY).2 h)

/-- On no-instances the maximal loneliness is below `dN`. -/
lemma ml_lt_of_no {R : Finset (ℕ × ℝ)} (hd : DistinctSpeeds R) {m dN : ℝ}
    (hm : ShiftedHardness.IsMLS (speedsOf R) (phaseOf R) m) (h : GapNo R dN) : m < dN := by
  by_contra hge
  push_neg at hge
  exact h (((lonelyS_iff hd dN).1 (hm.1.mono hge)))

/-- `x` is an `α`-approximation from below of the maximal loneliness `m`. -/
def ApproxBelow (α m x : ℝ) : Prop := x ≤ m ∧ m ≤ α * x

/-- An `α`-approximation with `α * dN ≤ dY` decides the promise problem by the test `dY ≤ α * x`. -/
theorem approx_decides {R : Finset (ℕ × ℝ)} {dY dN α m x : ℝ} {P : Prop} {n : ℕ}
    (W : GapWitness dY dN P n R)
    (hm : ShiftedHardness.IsMLS (speedsOf R) (phaseOf R) m) (hα : 0 < α) (hαd : α * dN ≤ dY)
    (hx : ApproxBelow α m x) :
    (P → dY ≤ α * x) ∧ (¬ P → α * x < dY) := by
  have hd := W.wf.2
  constructor
  · intro hP
    exact (ml_ge_of_yes hd hm (W.yes hP)).trans hx.2
  · intro hP
    have h1 : m < dN := ml_lt_of_no hd hm (W.no hP)
    have h2 : x < dN := lt_of_le_of_lt hx.1 h1
    calc α * x < α * dN := mul_lt_mul_of_pos_left h2 hα
      _ ≤ dY := hαd

/-! ### `dist1` helpers -/

lemma dist1_le_abs (x : ℝ) : dist1 x ≤ |x| := by
  simpa using ShiftedHardness.dist1_le_sub x 0

/-- Triangle inequality for the distance to `ℤ`. -/
lemma dist1_add_le (a b : ℝ) : dist1 (a + b) ≤ dist1 a + dist1 b := by
  have h := ShiftedHardness.dist1_le_sub (a + b) (round a + round b)
  have e : a + b - (((round a + round b : ℤ)) : ℝ) = (a - round a) + (b - round b) := by
    push_cast; ring
  rw [e] at h
  have h2 : |(a - round a) + (b - round b)| ≤ |a - round a| + |b - round b| :=
    abs_le.2 ⟨by linarith [neg_abs_le (a - round a), neg_abs_le (b - round b)],
      by linarith [le_abs_self (a - round a), le_abs_self (b - round b)]⟩
  exact h.trans h2

lemma dist1_sub_le (a b : ℝ) : dist1 (a - b) ≤ dist1 a + dist1 b := by
  have := dist1_add_le a (-b)
  rwa [dist1_neg, ← sub_eq_add_neg] at this

end ShiftedGap

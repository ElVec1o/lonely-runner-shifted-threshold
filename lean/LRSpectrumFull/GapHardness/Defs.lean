/-
# Constant-gap hardness of the maximal loneliness (G1): definitions.   STATUS: written, NOT compiled.

Normalisation of Paper A (Section `sec:longclock`, the corollary G1 of `thm:const`): for a finite set `V`
of positive integers with `n = |V|`, the yes value is `a/(n+1)` (an integer multiple of the conjectured
bound `1/(n+1)`), `kappa(V) = n * ML(V)`.  The gap problem `GAP(a, C)`:

* yes : `ML(V) = a/(n+1)`            (`GapYes V a`, literally `IsML V (a/(n+1))`);
* no  : `ML(V) < a/(C (n+1))`        (`GapNo V a C`, no `δ ≥ a/(C(n+1))` is achieved).

Only the predicate `Lonely` and the already formalised `IsML` of `LonelyNPWindow` are used; no
complexity class occurs in this file.  Everything here is proved (no `sorry`, no new axiom, no
`native_decide`).

* `thr`, `GapYes`, `GapNo`, `GapNoThr`      the definitions
* `lonely_mono`                             monotonicity in the speed set
* `not_lonely_of_gt_half`                   `ML ≤ 1/2` for nonempty `V`
* `gapYes_of_yesInst`, `gapNo_of_noInst`    from the two sides of `GSys.YesInst / NoInst` (threshold `1/M`
                                            and `1/(C M)`) when `|V| + 1 = a M`
* `gap_disjoint`                            yes and no instances are disjoint
* `GapRedSem a C`                           the EXISTENCE form of G1: for each 3-CNF some yes/no instance exists (no computability, no hardness content; see `SemTrivial.gapRedSem_iff_exists_yes`)
-/
import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.LonelyNPWindow
import LRSpectrumFull.LonelyNPRegime
import LRSpectrumFull.LonelyNPGap

open LonelyNP LonelyNPGap LonelyNPRegime

namespace GapHardness

/-- The threshold `a/(n+1)`, `n = |V|`. -/
noncomputable def thr (V : Finset ℕ) (a : ℕ) : ℝ := (a : ℝ) / ((V.card : ℝ) + 1)

/-- Yes side: `ML(V) = a/(n+1)`. -/
def GapYes (V : Finset ℕ) (a : ℕ) : Prop := IsML V (thr V a)

/-- No side with factor `C`: `ML(V) < a/(C (n+1))`, i.e. no time achieves `δ ≥ a/(C(n+1))`. -/
def GapNo (V : Finset ℕ) (a C : ℕ) : Prop :=
  ∀ δ : ℝ, (a : ℝ) / ((C : ℝ) * ((V.card : ℝ) + 1)) ≤ δ → ¬ Lonely V δ

lemma lonely_mono {V W : Finset ℕ} (hVW : V ⊆ W) {δ : ℝ} (h : Lonely W δ) : Lonely V δ := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun v hv => ht v (hVW hv)⟩

lemma not_lonely_of_gt_half (V : Finset ℕ) (hV : V.Nonempty) (δ : ℝ) (hδ : 1 / 2 < δ) :
    ¬ Lonely V δ := by
  rintro ⟨t, ht⟩
  obtain ⟨v, hv⟩ := hV
  have h1 := ht v hv
  have h2 : dist1 (t * v) ≤ 1 / 2 := abs_sub_round (t * v)
  linarith

/-- Cardinality bookkeeping: from `|V| + 1 = a M` the threshold `a/(n+1)` is `1/M`. -/
lemma thr_eq (V : Finset ℕ) (a M : ℕ) (ha : 1 ≤ a) (hM : 1 ≤ M) (hc : V.card + 1 = a * M) :
    thr V a = 1 / (M : ℝ) := by
  have h : (V.card : ℝ) + 1 = (a : ℝ) * M := by exact_mod_cast hc
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  unfold thr
  rw [h]
  field_simp

lemma gapYes_of_yesInst (V : Finset ℕ) (a M : ℕ) (ha : 1 ≤ a) (hM : 2 ≤ M)
    (hc : V.card + 1 = a * M) (hy : GSys.YesInst V M) : GapYes V a := by
  have hthr := thr_eq V a M ha (by omega) hc
  have hne : V.Nonempty := by
    apply Finset.card_pos.1
    have : 2 ≤ a * M := le_trans hM (Nat.le_mul_of_pos_left M ha)
    omega
  unfold GapYes IsML
  rw [hthr]
  refine ⟨hy.1, fun δ hδ => ?_⟩
  by_cases h1 : δ ≤ 1
  · exact hy.2 δ hδ h1
  · exact not_lonely_of_gt_half V hne δ (by linarith)

lemma gapNo_of_noInst (V : Finset ℕ) (a M C : ℕ) (ha : 1 ≤ a) (hM : 1 ≤ M)
    (hc : V.card + 1 = a * M) (hn : GSys.NoInst V M C) : GapNo V a C := by
  intro δ hδ
  have h : (V.card : ℝ) + 1 = (a : ℝ) * M := by exact_mod_cast hc
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  apply hn δ
  rw [h] at hδ
  have e : (a : ℝ) / ((C : ℝ) * ((a : ℝ) * M)) = 1 / ((C : ℝ) * M) := by
    rcases Nat.eq_zero_or_pos C with hC | hC
    · subst hC; simp
    · have hC' : (0 : ℝ) < C := by exact_mod_cast hC
      field_simp
  rw [e] at hδ
  exact hδ

/-- Yes and no are disjoint (`a ≥ 1`, `C ≥ 1`). -/
theorem gap_disjoint (V : Finset ℕ) (a C : ℕ) (hC : 1 ≤ C) (hy : GapYes V a) (hn : GapNo V a C) :
    False := by
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hpos : (0 : ℝ) < (V.card : ℝ) + 1 := by positivity
  have hC0 : (0 : ℝ) < C := by linarith
  have hle : (a : ℝ) / ((C : ℝ) * ((V.card : ℝ) + 1)) ≤ thr V a := by
    unfold thr
    rw [div_le_div_iff₀ (mul_pos hC0 hpos) hpos]
    have h0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have h1 : ((V.card : ℝ) + 1) ≤ (C : ℝ) * ((V.card : ℝ) + 1) := by nlinarith
    exact mul_le_mul_of_nonneg_left h1 h0
  exact hn _ hle hy.1

/-- The normalised value `κ = n · ML`.  `KappaIs V κ` says that `ML(V) = κ / n`. -/
def KappaIs (V : Finset ℕ) (κ : ℝ) : Prop := IsML V (κ / (V.card : ℝ))

lemma gapYes_kappa (V : Finset ℕ) (a : ℕ) (hV : 0 < V.card) (h : GapYes V a) :
    KappaIs V ((a : ℝ) * V.card / ((V.card : ℝ) + 1)) := by
  have hn : (0 : ℝ) < V.card := by exact_mod_cast hV
  have e : (a : ℝ) * V.card / ((V.card : ℝ) + 1) / (V.card : ℝ) = thr V a := by
    unfold thr; field_simp
  unfold KappaIs
  rw [e]
  exact h

/-- **The existence form of G1** for constants `a`, `C`: for every 3-CNF formula there EXISTS a finite speed set
which is a yes instance if the formula is satisfiable and a no instance (factor `C`) otherwise.
This is a classical existence statement: no computability and no running time, and no dependence on the formula
beyond the case split.  It is equivalent to the existence of one yes instance (`SemTrivial.gapRedSem_iff_exists_yes`)
and carries NO hardness content.  The hardness theorems are `G1_PT`, `gap_np_hard`, `gap_np_hard_tm`. -/
def GapRedSem (a C : ℕ) : Prop :=
  ∀ (ν : ℕ) (Φ : Finset (Clause ν)), (∀ Cl ∈ Φ, Cl.Nonempty) →
    (∀ Cl ∈ Φ, ∀ l ∈ Cl, ∀ l' ∈ Cl, l.1 = l'.1 → l = l') → (∀ Cl ∈ Φ, Cl.card ≤ 3) →
    ∃ V : Finset ℕ, (Sat Φ → GapYes V a) ∧ (¬ Sat Φ → GapNo V a C)

/-- A larger factor is a stronger no-statement: `GapNo V a C'` implies `GapNo V a C` for `C ≤ C'`
(`C ≥ 1`). -/
lemma gapNo_mono {V : Finset ℕ} {a C C' : ℕ} (hC : 1 ≤ C) (hCC : C ≤ C') (h : GapNo V a C') :
    GapNo V a C := by
  intro δ hδ
  apply h δ
  have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hCC' : (C : ℝ) ≤ C' := by exact_mod_cast hCC
  have hpos : (0 : ℝ) < (V.card : ℝ) + 1 := by positivity
  have h0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hC0 : (0 : ℝ) < C := by linarith
  have hC'0 : (0 : ℝ) < C' := by linarith
  refine le_trans ?_ hδ
  rw [div_le_div_iff₀ (mul_pos hC'0 hpos) (mul_pos hC0 hpos)]
  have : (C : ℝ) * ((V.card : ℝ) + 1) ≤ (C' : ℝ) * ((V.card : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hCC' hpos.le
  exact mul_le_mul_of_nonneg_left this h0

lemma gapRedSem_mono {a C C' : ℕ} (hC : 1 ≤ C) (hCC : C ≤ C') (h : GapRedSem a C') :
    GapRedSem a C := by
  intro ν Φ h1 h2 h3
  obtain ⟨V, hy, hn⟩ := h ν Φ h1 h2 h3
  exact ⟨V, hy, fun hns => gapNo_mono hC hCC (hn hns)⟩

end GapHardness

/-
# What the semantic gap statements really say, and positivity helpers.   STATUS: written, NOT compiled.

Seat LEAN_FIX1, 2026-12-27 (answer to FIDELITY_G1S1 section 1.1, 1.7 and recommended action 3).

`GapRedSem a C` has the shape `forall formula, exists V, (Sat -> GapYes V a) /\ (not Sat -> GapNo V a C)`
with `Sat` a bare proposition and no computability.  Classically this carries no hardness content.
This file PROVES that precisely (so that no reader mistakes it for hardness):

* `gapNo_singleton_one`       `{1}` is a no instance as soon as `C < a` (because `ML <= 1/2`).
* `gapRedSem_iff_exists_yes`  for `1 <= C < a`:  `GapRedSem a C  <->  exists V, GapYes V a`.
                              So the semantic statement is EXACTLY the existence of one yes instance.
* `zero_not_mem_of_gapYes`    a yes instance never contains the speed `0`.
* `zfix`, `zfix_pos`, ...     the post-processing used for positivity (`NPHardPos.lean`).

Imports only `Defs`.  No sorry, no native_decide, no new axiom.
-/
import Mathlib
import LRSpectrumFull.GapHardness.Defs

open LonelyNP LonelyNPGap LonelyNPRegime

namespace GapHardness

lemma dist1_at_zero : dist1 ((0 : ℝ)) = 0 := by simp [dist1]

/-- A yes instance contains no zero speed (`ML(V) = a/(n+1) > 0`, while the speed `0` forces distance `0`). -/
lemma zero_not_mem_of_gapYes {V : Finset ℕ} {a : ℕ} (ha : 1 ≤ a) (h : GapYes V a) :
    (0 : ℕ) ∉ V := by
  intro h0
  have h' : IsML V (thr V a) := h
  obtain ⟨⟨t, ht⟩, _⟩ := h'
  have h1 := ht 0 h0
  have hpos : 0 < thr V a := by
    unfold thr
    have : (0 : ℝ) < a := by exact_mod_cast ha
    exact div_pos this (by positivity)
  have h2 : dist1 (t * ((0 : ℕ) : ℝ)) = 0 := by simp [dist1]
  linarith

/-- If `C < a`, the one-runner set `{1}` is a no instance: `ML({1}) = 1/2 < a/(2C)`. -/
lemma gapNo_singleton_one (C a : ℕ) (hC : 1 ≤ C) (ha : C < a) : GapNo ({1} : Finset ℕ) a C := by
  rintro δ hδ ⟨t, ht⟩
  have h1 := ht 1 (Finset.mem_singleton_self 1)
  have h2 : dist1 (t * ((1 : ℕ) : ℝ)) ≤ 1 / 2 := abs_sub_round _
  simp only [Finset.card_singleton, Nat.cast_one] at hδ
  have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hCa : (C : ℝ) + 1 ≤ a := by exact_mod_cast ha
  have hC0 : (0 : ℝ) < C := by linarith
  have h3 : (1 : ℝ) / 2 < (a : ℝ) / ((C : ℝ) * (1 + 1)) := by
    rw [lt_div_iff₀ (mul_pos hC0 (by norm_num))]
    linarith
  exact absurd (lt_of_lt_of_le h3 (hδ.trans (h1.trans h2))) (lt_irrefl _)

/-- **The semantic form of G1 is equivalent to the existence of ONE yes instance** (for `1 <= C < a`).
The formula plays no role: this is the formal version of the audit finding that `GapRedSem` has no
hardness content.  Hardness is carried only by `G1_PT`, `gap_np_hard`, `gap_np_hard_tm`. -/
theorem gapRedSem_iff_exists_yes (a C : ℕ) (hC : 1 ≤ C) (ha : C < a) :
    GapRedSem a C ↔ ∃ V : Finset ℕ, GapYes V a := by
  constructor
  · intro h
    obtain ⟨V, hy, -⟩ := h 0 (∅ : Finset (Clause 0)) (by simp) (by simp) (by simp)
    exact ⟨V, hy ⟨fun i => i.elim0, by simp⟩⟩
  · rintro ⟨V1, hV1⟩ ν Φ _ _ _
    by_cases hs : Sat Φ
    · exact ⟨V1, fun _ => hV1, fun hn => absurd hs hn⟩
    · exact ⟨{1}, fun h => absurd h hs, fun _ => gapNo_singleton_one C a hC ha⟩

/-! ### Positivity post-processing -/

/-- Replace a list containing `0` by the fixed list `[1]`; leave every other list unchanged. -/
def zfix (l : List ℕ) : List ℕ := if decide ((0 : ℕ) ∈ l) then [1] else l

lemma zfix_of_mem {l : List ℕ} (h : (0 : ℕ) ∈ l) : zfix l = [1] := by simp [zfix, h]

lemma zfix_of_not_mem {l : List ℕ} (h : (0 : ℕ) ∉ l) : zfix l = l := by simp [zfix, h]

lemma zfix_pos (l : List ℕ) : ∀ v ∈ zfix l, 0 < v := by
  intro v hv
  by_cases h : (0 : ℕ) ∈ l
  · rw [zfix_of_mem h] at hv
    simp at hv
    omega
  · rw [zfix_of_not_mem h] at hv
    exact Nat.pos_of_ne_zero (fun hv0 => h (hv0 ▸ hv))

end GapHardness

#print axioms GapHardness.gapRedSem_iff_exists_yes
#print axioms GapHardness.zero_not_mem_of_gapYes
#print axioms GapHardness.zfix_pos

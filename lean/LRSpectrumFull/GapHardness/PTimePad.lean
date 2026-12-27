/-
# Explicit padding for the polynomial-time map (P1, part 1).   STATUS: written, NOT compiled.

`Pad.pad_gap` chooses the padding speeds non-constructively (`Set.Infinite.exists_subset_card_eq`).  For
a polynomial-time map the padding list must be explicit.  Here the padding speeds are

    padSpeed S Bnd i = (1 + M (Bnd + i)) L ,    i = 0, 1, ..., r - 1 ,

where `Bnd` is any upper bound of the speeds of `S.V` (in the list-level map: the SUM of the list, which
is computable and bounds every entry).  Every padding speed exceeds `Bnd`, hence is new; no membership
test and no `List.take` are needed.  The only property used is `speed ≡ 1 (mod M)` (`Pad.pad_far`).

* `mem_le_sum`        : an entry of a list of naturals is at most the sum.
* `padSpeed`, `padSet`: the speeds and the finite set of the first `r` of them.
* `padSpeed_inj`, `padSet_card`, `padSet_disjoint`.
* `pad_gap_exp`       : the explicit form of `Pad.pad_gap`.
-/
import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.LonelyNPSharp
import LRSpectrumFull.LonelyNPRegime
import LRSpectrumFull.LonelyNPGap
import LRSpectrumFull.GapHardness.Defs
import LRSpectrumFull.GapHardness.Pad

open Finset LonelyNP LonelyNPSharp LonelyNPRegime LonelyNPGap

namespace GapHardness

lemma mem_le_sum : ∀ (l : List ℕ) (v : ℕ), v ∈ l → v ≤ l.sum
  | [], v, h => absurd h (by simp)
  | x :: t, v, h => by
      rw [List.sum_cons]
      rcases List.mem_cons.1 h with h | h
      · omega
      · have := mem_le_sum t v h
        omega

/-- The `i`-th padding speed. -/
def padSpeed (S : GSys) (Bnd i : ℕ) : ℕ := (1 + S.M * (Bnd + i)) * S.L

/-- The first `r` padding speeds. -/
def padSet (S : GSys) (Bnd r : ℕ) : Finset ℕ := (Finset.range r).image (padSpeed S Bnd)

lemma padSpeed_inj (S : GSys) (Bnd : ℕ) : Function.Injective (padSpeed S Bnd) := by
  intro i i' h
  unfold padSpeed at h
  have hL := S.L_pos
  have hM := S.M_pos
  have h1 : 1 + S.M * (Bnd + i) = 1 + S.M * (Bnd + i') := Nat.eq_of_mul_eq_mul_right hL h
  have h2 : S.M * (Bnd + i) = S.M * (Bnd + i') := by omega
  have h3 := Nat.eq_of_mul_eq_mul_left hM h2
  omega

lemma padSet_card (S : GSys) (Bnd r : ℕ) : (padSet S Bnd r).card = r := by
  unfold padSet
  rw [Finset.card_image_of_injective _ (padSpeed_inj S Bnd), Finset.card_range]

lemma padSet_disjoint (S : GSys) (Bnd r : ℕ) (hB : ∀ v ∈ S.V, v ≤ Bnd) :
    Disjoint S.V (padSet S Bnd r) := by
  rw [Finset.disjoint_left]
  intro v hv hvP
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hvP
  have h := hB _ hv
  unfold padSpeed at h
  have hL := S.L_pos
  have hM := S.M_pos
  have h1 : Bnd + i ≤ S.M * (Bnd + i) := Nat.le_mul_of_pos_left _ hM
  have h2 : 1 + S.M * (Bnd + i) ≤ (1 + S.M * (Bnd + i)) * S.L := Nat.le_mul_of_pos_right _ hL
  omega

/-- **Explicit padding.**  `S` a `GSys`, `|S.V| + 1 ≤ a M`, `Bnd` an upper bound of `S.V`.  With
`V = S.V ∪ padSet S Bnd (a M - 1 - |S.V|)` one has `|V| + 1 = a M`, an admissible solution gives
`GapYes V a` and no solution gives `GapNo V a S.C`. -/
theorem pad_gap_exp (S : GSys) (a : ℕ) (ha : 1 ≤ a) (hcard : S.V.card + 1 ≤ a * S.M)
    (Bnd : ℕ) (hB : ∀ v ∈ S.V, v ≤ Bnd) :
    (S.V ∪ padSet S Bnd (a * S.M - 1 - S.V.card)).card + 1 = a * S.M ∧
    ((∃ x : ℤ, S.Solves x ∧ S.Adm x) →
      GapYes (S.V ∪ padSet S Bnd (a * S.M - 1 - S.V.card)) a) ∧
    ((¬ ∃ x : ℤ, S.Solves x) →
      GapNo (S.V ∪ padSet S Bnd (a * S.M - 1 - S.V.card)) a S.C) := by
  classical
  set P := padSet S Bnd (a * S.M - 1 - S.V.card) with hP
  have hdisj : Disjoint S.V P := padSet_disjoint S Bnd _ hB
  have hVc : (S.V ∪ P).card + 1 = a * S.M := by
    rw [Finset.card_union_of_disjoint hdisj, hP, padSet_card]
    omega
  have hsub : S.V ⊆ S.V ∪ P := Finset.subset_union_left
  have hM4 := S.hM
  refine ⟨hVc, ?_, ?_⟩
  · rintro ⟨x, hx, hadm⟩
    obtain ⟨a', ha1, hall⟩ := S.complete_time x hx hadm
    apply gapYes_of_yesInst (S.V ∪ P) a S.M ha (by omega) hVc
    unfold LonelyNPGap.GSys.YesInst
    refine ⟨⟨(a' : ℝ) / (S.M * S.L), fun v hv => ?_⟩, fun δ h1 h2 hl => ?_⟩
    · rcases Finset.mem_union.1 hv with hv | hv
      · exact hall v hv
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv
        exact pad_far S a' ha1 (Bnd + i)
    · exact S.not_lonely_above δ h1 h2 (lonely_mono hsub hl)
  · intro hns
    apply gapNo_of_noInst (S.V ∪ P) a S.M S.C ha (by omega) hVc
    unfold LonelyNPGap.GSys.NoInst
    intro δ hδ hl
    exact S.gap_no hns δ hδ (lonely_mono hsub hl)

end GapHardness

#print axioms GapHardness.pad_gap_exp

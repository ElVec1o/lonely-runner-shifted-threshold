/-
# NP-hardness of the constant-gap problem with positive speeds.   STATUS: written, NOT compiled.

Seat LEAN_FIX1, 2026-12-27 (FIDELITY_G1S1 section 1.7: positivity of the speeds was not part of
`gap_np_hard`).

`gap_np_hard_pos`   `gap_np_hard` with `forall v in f x, 0 < v` conjoined.  The reduction of `NPHard.lean`
                    is post-composed with `zfix` (a list containing `0` is replaced by `[1]`).  This is
                    sound because
                    * a yes instance never contains `0` (`zero_not_mem_of_gapYes`), so `zfix` does not change it;
                    * `[1]` is a no instance whenever `C < a` (`gapNo_singleton_one`), and `C < a0` follows from
                      `a0 >= aLean C + 1`.
                    `zfix` is `PTime` (`PTime.list_elem` decides `0 in l`), hence `ptime_zfix`.
                    Thus the positive-speed statement does not need to open the construction.
`gap_np_hard_pos_tm`  the machine form (Mathlib `TM2ComputableInPolyTime`, finite alphabets).
`gap_np_hard_pos_exists`  every integer `C >= 2`.
`gap_np_hard_pos_univ / _empty`  non-vacuity: the two trivial `NPtm` languages.

Same limits as `NPHard.lean` (promise problem, weak NP-hardness, `NPtm`, `a0 >= aLean C + 1`).
-/
import Mathlib
import LRSpectrumFull.GapHardness.NPHard
import LRSpectrumFull.GapHardness.SemTrivial
import LRSpectrumFull.GapHardness.ALean2

namespace GapHardness

open LonelyCx LonelyCxGap LonelyNP LonelyNPGap LonelyNPRegime Turing LonelyCx.TM2P LonelyCx.TM2Q
  LonelyCx.TM2T LonelyCx.TM2U LonelyCx.BSM

theorem ptime_zfix {α : Type} [Enc α] {g : α → List ℕ} (hg : PTime g) :
    PTime (fun x => zfix (g x)) := by
  have h := PTime.ite' (c := fun x => decide ((0 : ℕ) ∈ g x)) (f := fun _ => ([1] : List ℕ))
    (g := g) (PTime.list_elem.comp' ((PTime.const' (0 : ℕ)).pair' hg))
    (PTime.const' ([1] : List ℕ)) hg
  exact h.of_eq fun x => rfl

lemma C_lt_of_aLean {C a0 : ℕ} (ha : aLean C + 1 ≤ a0) : C < a0 := by
  have h1 : C ≤ 4 * C * (2 * C + 1) := by nlinarith [Nat.zero_le (C * C)]
  have h2 := ha
  unfold aLean at h2
  omega

/-- **G1 as an NP-hardness theorem, with positive speeds.** -/
theorem gap_np_hard_pos (C : ℕ) (hC : 1 ≤ C) (a0 : ℕ) (ha : aLean C + 1 ≤ a0) :
    ∀ (α : Type) [Enc α] [SerPT α] (L : Set α), NPtm L →
      ∃ f : α → List ℕ, PTime f ∧ (∀ x, ∀ v ∈ f x, 0 < v) ∧
        ∀ x, (x ∈ L → f x ∈ GAPYES a0) ∧ (x ∉ L → f x ∈ GAPNO a0 C) := by
  intro α _ _ L hL
  obtain ⟨g, hg, hge⟩ := gap_np_hard C hC a0 ha α L hL
  have hCa : C < a0 := C_lt_of_aLean ha
  have ha1 : 1 ≤ a0 := by omega
  refine ⟨fun x => zfix (g x), ptime_zfix hg, fun x => zfix_pos (g x), fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have hy := (hge x).1 hx
    obtain ⟨hnd, hy2⟩ := hy
    have h0 : (0 : ℕ) ∉ g x := fun h0 => zero_not_mem_of_gapYes ha1 hy2 (List.mem_toFinset.2 h0)
    show zfix (g x) ∈ GAPYES a0
    rw [zfix_of_not_mem h0]
    exact ⟨hnd, hy2⟩
  · have hn := (hge x).2 hx
    show zfix (g x) ∈ GAPNO a0 C
    by_cases h0 : (0 : ℕ) ∈ g x
    · rw [zfix_of_mem h0]
      refine ⟨List.nodup_singleton 1, ?_⟩
      have e : ([1] : List ℕ).toFinset = {1} := by simp
      show GapNo ([1] : List ℕ).toFinset a0 C
      rw [e]
      exact gapNo_singleton_one C a0 hC hCa
    · rw [zfix_of_not_mem h0]
      exact hn

/-- Every integer `C ≥ 2`, positive speeds. -/
theorem gap_np_hard_pos_exists (C : ℕ) (hC : 2 ≤ C) :
    ∃ aC : ℕ, ∀ a0 : ℕ, aC < a0 →
      ∀ (α : Type) [Enc α] [SerPT α] (L : Set α), NPtm L →
        ∃ f : α → List ℕ, PTime f ∧ (∀ x, ∀ v ∈ f x, 0 < v) ∧
          ∀ x, (x ∈ L → f x ∈ GAPYES a0) ∧ (x ∉ L → f x ∈ GAPNO a0 C) :=
  ⟨aLean C, fun a0 ha => gap_np_hard_pos C (by omega) a0 ha⟩

/-- Machine form with positive speeds. -/
theorem gap_np_hard_pos_tm (C : ℕ) (hC : 1 ≤ C) (a0 : ℕ) (ha : aLean C + 1 ≤ a0) :
    ∀ (α : Type) [Enc α] [SerPT α] (L : Set α), NPtm L →
      ∃ f : α → List ℕ, (∀ x, ∀ v ∈ f x, 0 < v) ∧
        (∀ x, (x ∈ L → f x ∈ GAPYES a0) ∧ (x ∉ L → f x ∈ GAPNO a0 C)) ∧
        ∃ T : TM2ComputableInPolyTime (fun a => ser (enc a)) (fun b => ser (enc b)) f,
          ∀ k, Finite (T.tm.Γ k) := by
  intro α _ _ L hL
  obtain ⟨f, hf, hpos, hfe⟩ := gap_np_hard_pos C hC a0 ha α L hL
  obtain ⟨T, hT⟩ := PTime.tm2_fin hf
  exact ⟨f, hpos, hfe, T, hT⟩

/-! ### Non-vacuity: the two trivial languages -/

theorem gap_np_hard_pos_univ :
    ∃ f : ℕ → List ℕ, PTime f ∧ (∀ x, ∀ v ∈ f x, 0 < v) ∧
      ∀ x, (x ∈ (Set.univ : Set ℕ) → f x ∈ GAPYES 53) ∧ (x ∉ (Set.univ : Set ℕ) → f x ∈ GAPNO 53 2) :=
  gap_np_hard_pos 2 (by norm_num) 53 (aLean_two_succ_le) ℕ Set.univ NPtm.univ

theorem gap_np_hard_pos_empty :
    ∃ f : ℕ → List ℕ, PTime f ∧ (∀ x, ∀ v ∈ f x, 0 < v) ∧
      ∀ x, (x ∈ (∅ : Set ℕ) → f x ∈ GAPYES 53) ∧ (x ∉ (∅ : Set ℕ) → f x ∈ GAPNO 53 2) :=
  gap_np_hard_pos 2 (by norm_num) 53 (aLean_two_succ_le) ℕ ∅ NPtm.empty

end GapHardness

#print axioms GapHardness.gap_np_hard_pos
#print axioms GapHardness.gap_np_hard_pos_tm
#print axioms GapHardness.gap_np_hard_pos_univ

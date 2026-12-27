/-
# The explicit yes time of a `GSys` and padding to `n + 1 = a M`.   STATUS: written, NOT compiled.

* `GSys.complete_time` : the proof of `GSys.complete` (LonelyNPGap) keeping the time: if `x` is an admissible
  solution then `t = a/(M L)` with `a ≡ 1 (mod M)` has `dist1 (t v) ≥ 1/M` for all `v ∈ S.V`.  The body is a
  verbatim copy of `GSys.complete` (only the head and the `refine` line differ).
* `padCand S`          : the speeds `(1 + M i) L`, `i ∈ ℕ`, that are not in `S.V` (an infinite set).
* `pad_gap`            : **the padding step of Theorem G1**.  If `|S.V| + 1 ≤ a M` there is `V ⊇ S.V` with
  `|V| + 1 = a M` such that an admissible solution gives `GapYes V a` and no solution gives `GapNo V a C`.

Design note (differs from the paper): the paper pads with the explicit speeds `j_r L`, `j_r = (3^k N + r) M + 1`
and must then show that the padding speeds are new (they are not multiples of `L` in the other families).
Here the padding speeds are chosen from the infinite set `padCand S`, which avoids `S.V` by construction, so
no disjointness argument is needed; the only property used is `j ≡ 1 (mod M)`.
-/
import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.LonelyNPSharp
import LRSpectrumFull.LonelyNPRegime
import LRSpectrumFull.LonelyNPGap
import LRSpectrumFull.GapHardness.Defs

open Finset LonelyNP LonelyNPSharp LonelyNPRegime

namespace LonelyNPGap
namespace GSys

variable (S : GSys)

theorem complete_time (x : ℤ) (hx : S.Solves x) (hadm : S.Adm x) :
    ∃ a : ℤ, a ≡ 1 [ZMOD S.M] ∧ ∀ v ∈ S.V, 1 / (S.M : ℝ) ≤ dist1 (((a : ℝ) / (S.M * S.L)) * v) := by
  obtain ⟨a, ha1, ha2, ha3⟩ := S.exists_a x
  have hMr : (0 : ℝ) < S.M := by exact_mod_cast S.M_pos
  have hLr : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hhr : (0 : ℝ) < S.h := by exact_mod_cast S.hpos
  have hPr : (0 : ℝ) < S.Pr := by exact_mod_cast S.Pr_pos
  have hLe : (S.L : ℝ) = S.h * S.Pr := by unfold GSys.L; push_cast; ring
  refine ⟨a, ha1, fun v hv => ?_⟩
  rcases (S.mem_V_iff v).1 hv with ⟨i, hi, j, hj1, hj2, hd, rfl⟩ | ⟨c, hc1, hc2, hc3, rfl⟩ |
    ⟨p, hp, rfl⟩ | ⟨y, hy, z, hz1, hz2, rfl⟩
  · have e : (a : ℝ) / (S.M * S.L) * ((S.g ^ i * j * S.L : ℕ) : ℝ) =
        ((a * ((S.g ^ i * j : ℕ) : ℤ) : ℤ) : ℝ) / (S.M : ℕ) := by
      push_cast; field_simp
    rw [e]; exact S.ge_clock a ha1 i j hd
  · have e : (a : ℝ) / (S.M * S.L) * ((c * S.M * S.B * S.Pr : ℕ) : ℝ) =
        ((((S.B : ℤ) * a) * c : ℤ) : ℝ) / (S.h : ℕ) := by
      rw [hLe]; push_cast; field_simp
    rw [e]; exact S.ge_ref _ ha2 c hc2 hc3
  · have hpP : p ∈ S.P := S.hZP hp
    obtain ⟨e', he'⟩ := S.p_dvd_Pr p hpP
    have hp0 : 0 < p := (S.hPp p hpP).pos
    have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
    have hdiv : S.Pr / p = e' := by rw [he']; exact Nat.mul_div_cancel_left e' hp0
    have he'r : (S.Pr : ℝ) = p * e' := by exact_mod_cast he'
    have he0 : (0 : ℝ) < e' := by
      have : 0 < S.Pr := S.Pr_pos
      rw [he'] at this
      exact_mod_cast Nat.pos_of_mul_pos_left this
    have e : (a : ℝ) / (S.M * S.L) * ((S.M * S.B * S.h * (S.Pr / p) : ℕ) : ℝ) =
        (((S.B : ℤ) * a : ℤ) : ℝ) / p := by
      rw [hdiv, hLe, he'r]; push_cast; field_simp
    rw [e]
    exact S.ge_Z _ x ha3 p hpP (hx.1 p hp) (S.hPM p hpP)
  · obtain ⟨r, q, j⟩ := y
    have hyq := S.hY (r, q, j) hy
    have hq0 : 0 < q := S.q_pos (r, q, j) hy
    have hqd := S.q_dvd_Pr (r, q, j) hy
    obtain ⟨f, hf⟩ := hqd
    have hq0r : (0 : ℝ) < q := by exact_mod_cast hq0
    have hdiv : S.Pr / q = f := by rw [hf]; exact Nat.mul_div_cancel_left f hq0
    have hfr : (S.Pr : ℝ) = q * f := by exact_mod_cast hf
    have hcop := S.coprime_h_q (r, q, j) hy
    obtain ⟨hc1, hclt, hcmod, hcr⟩ := cfun_spec S.h r q S.hh.one_lt hq0 hcop hyq.2.2.1
    set c0 := cfun S.h r q with hc0
    have e : (a : ℝ) / (S.M * S.L) * ((coff S.h r q j z * S.M * S.B * (S.Pr / q) : ℕ) : ℝ) =
        ((((S.B : ℤ) * a) * (coff S.h r q j z : ℕ) : ℤ) : ℝ) / ((S.h * q : ℕ) : ℝ) := by
      rw [hdiv, hLe, hfr]; push_cast
      have hf0 : (f : ℝ) ≠ 0 := by
        have : 0 < S.Pr := S.Pr_pos
        rw [hf] at this
        exact_mod_cast (Nat.pos_of_mul_pos_left this).ne'
      field_simp
    rw [e]
    have hD : 0 < S.h * q := Nat.mul_pos S.hpos hq0
    set u : ℤ := (c0 : ℤ) * ((S.B : ℤ) * a) with hu
    have hmod : (((S.B : ℤ) * a) * (coff S.h r q j z : ℕ) : ℤ) ≡ (z : ℤ) * j * u [ZMOD ((S.h * q : ℕ) : ℤ)] := by
      have h1 := (coff_modeq S.h r q j z).mul_left ((S.B : ℤ) * a)
      have h2 : ((S.B : ℤ) * a) * ((z : ℤ) * j * c0) = (z : ℤ) * j * u := by rw [hu]; ring
      rw [h2] at h1
      exact h1
    rw [dist1_cong _ _ (S.h * q) hD hmod]
    have hc0h : (c0 : ℤ) ≡ 1 [ZMOD S.h] := by
      have : c0 ≡ 1 [MOD S.h] := by
        unfold Nat.ModEq; rw [hcmod, Nat.mod_eq_of_lt S.hh.one_lt]
      exact_mod_cast Int.natCast_modEq_iff.2 this
    have hu1 : u ≡ 1 [ZMOD S.h] := by
      have := hc0h.mul ha2
      rw [hu]; simpa using this
    have hqPr : ((q : ℕ) : ℤ) ∣ (S.Pr : ℤ) := by exact_mod_cast (⟨f, hf⟩ : q ∣ S.Pr)
    have hu2 : u * r ≡ x [ZMOD q] := by
      have h1 : u * r = ((S.B : ℤ) * a) * ((c0 : ℤ) * r) := by rw [hu]; ring
      have h2 : ((S.B : ℤ) * a) * ((c0 : ℤ) * r) ≡ ((S.B : ℤ) * a) * 1 [ZMOD q] := hcr.mul_left _
      rw [h1]
      exact h2.trans (by simpa using Int.ModEq.of_dvd hqPr ha3)
    exact hadm (r, q, j) hy z hz1 hz2 u hu1 hu2


end GSys
end LonelyNPGap

open LonelyNPGap

namespace GapHardness

/-- Candidate padding speeds: `(1 + M i) L`, not already in `S.V`. -/
def padCand (S : GSys) : Set ℕ := {v | ∃ i : ℕ, v = (1 + S.M * i) * S.L} \ (S.V : Set ℕ)

lemma padCand_infinite (S : GSys) : (padCand S).Infinite := by
  have hL := S.L_pos
  have hM := S.M_pos
  have hinj : Function.Injective (fun i : ℕ => (1 + S.M * i) * S.L) := by
    intro i i' h
    have h1 : 1 + S.M * i = 1 + S.M * i' := Nat.eq_of_mul_eq_mul_right hL h
    have h2 : S.M * i = S.M * i' := by omega
    exact Nat.eq_of_mul_eq_mul_left hM h2
  have h1 : (Set.range (fun i : ℕ => (1 + S.M * i) * S.L)).Infinite :=
    Set.infinite_range_of_injective hinj
  have h2 : {v | ∃ i : ℕ, v = (1 + S.M * i) * S.L} = Set.range (fun i : ℕ => (1 + S.M * i) * S.L) := by
    ext v
    constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, hi.symm⟩
  unfold padCand
  rw [h2]
  exact h1.diff S.V.finite_toSet

/-- A padding speed `(1 + M i) L` is `1/M`-far from `ℤ` at the time `a/(M L)`, `a ≡ 1 (M)`. -/
lemma pad_far (S : GSys) (a : ℤ) (ha : a ≡ 1 [ZMOD S.M]) (i : ℕ) :
    1 / (S.M : ℝ) ≤ dist1 (((a : ℝ) / (S.M * S.L)) * (((1 + S.M * i) * S.L : ℕ) : ℝ)) := by
  have hM0 : (0 : ℝ) < S.M := by exact_mod_cast S.M_pos
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have e : ((a : ℝ) / (S.M * S.L)) * (((1 + S.M * i) * S.L : ℕ) : ℝ) =
      ((a * ((1 + S.M * i : ℕ) : ℤ) : ℤ) : ℝ) / (S.M : ℕ) := by
    push_cast
    field_simp
  rw [e]
  have key := dist1_ge_of_int (a * ((1 + S.M * i : ℕ) : ℤ)) S.M S.M_pos 1 (fun k => ?_)
  · simpa using key
  · apply Int.one_le_abs
    intro h0
    obtain ⟨m', hm'⟩ := Int.modEq_iff_dvd.1 ha.symm
    -- a - 1 = M m' ; a (1 + M i) = k M  ⇒  a = M (k - a i)
    have h1 : a = (S.M : ℤ) * (k - a * i) := by
      push_cast at h0
      linear_combination h0
    have h2 : (S.M : ℤ) ∣ 1 := ⟨(k - a * i) - m', by linear_combination h1 - hm'⟩
    have h3 := Int.eq_one_of_dvd_one (Nat.cast_nonneg S.M) h2
    have := S.hM
    omega

/-- **Padding (the last step of Theorem G1).**  Let `S` be a `GSys` with `|S.V| + 1 ≤ a M` (`a ≥ 1`).
Then there is `V ⊇ S.V` with `|V| + 1 = a M` such that

* an admissible solution of `S` gives `GapYes V a`  (`ML(V) = a/(|V|+1) = 1/M`);
* no solution of `S` gives `GapNo V a S.C`          (`ML(V) < a/(C (|V|+1)) = 1/(C M)`).

The padding speeds are `(1 + M i) L ∉ S.V`, hence new; a larger set can only lower `ML`, so the no side is
inherited, and the yes time `a/(M L)` of `complete_time` stays good for the padding speeds. -/
theorem pad_gap (S : GSys) (a : ℕ) (ha : 1 ≤ a) (hcard : S.V.card + 1 ≤ a * S.M) :
    ∃ V : Finset ℕ, S.V ⊆ V ∧ V.card + 1 = a * S.M ∧
      ((∃ x : ℤ, S.Solves x ∧ S.Adm x) → GapYes V a) ∧
      ((¬ ∃ x : ℤ, S.Solves x) → GapNo V a S.C) := by
  classical
  obtain ⟨P, hPsub, hPcard⟩ := (padCand_infinite S).exists_subset_card_eq (a * S.M - 1 - S.V.card)
  have hdisj : Disjoint S.V P := by
    rw [Finset.disjoint_left]
    intro v hv hvP
    exact (hPsub (Finset.mem_coe.2 hvP)).2 (Finset.mem_coe.2 hv)
  have hVc : (S.V ∪ P).card + 1 = a * S.M := by
    rw [Finset.card_union_of_disjoint hdisj, hPcard]
    omega
  have hsub : S.V ⊆ S.V ∪ P := Finset.subset_union_left
  have hM4 := S.hM
  refine ⟨S.V ∪ P, hsub, hVc, ?_, ?_⟩
  · rintro ⟨x, hx, hadm⟩
    obtain ⟨a', ha1, hall⟩ := S.complete_time x hx hadm
    apply gapYes_of_yesInst (S.V ∪ P) a S.M ha (by omega) hVc
    unfold LonelyNPGap.GSys.YesInst
    refine ⟨⟨(a' : ℝ) / (S.M * S.L), fun v hv => ?_⟩, fun δ h1 h2 hl => ?_⟩
    · rcases Finset.mem_union.1 hv with hv | hv
      · exact hall v hv
      · obtain ⟨⟨i, hi⟩, _⟩ := hPsub (Finset.mem_coe.2 hv)
        rw [hi]
        exact pad_far S a' ha1 i
    · exact S.not_lonely_above δ h1 h2 (lonely_mono hsub hl)
  · intro hns
    apply gapNo_of_noInst (S.V ∪ P) a S.M S.C ha (by omega) hVc
    unfold LonelyNPGap.GSys.NoInst
    intro δ hδ hl
    exact S.gap_no hns δ hδ (lonely_mono hsub hl)

end GapHardness

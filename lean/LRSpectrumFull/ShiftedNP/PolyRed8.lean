import Mathlib
import LRSpectrumFull.ShiftedNP.PolyRed7

/-!
# Link 2d: correctness of the computable runner list

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  CI build pending.

`runsF_correct`: for `D : CNFData ν`, `CnfHyp D M` and a list `cls` matching the class system `cnfS D`:
`runsF (cnfL D) M (cnfG D) cls ∈ SHLONELY1 ↔ Sat D.Φ`.
-/

open Finset LonelyNP LonelyNPRegime ShiftedHardness LonelyCx

namespace ShiftedNP

lemma shift_arith (Q cc ρc : ℕ) (y1 : ℤ) (hQ : 0 < Q) (hm : (ρc : ℤ) ≡ y1 [ZMOD (Q : ℤ)]) :
    ∃ n : ℤ, -((cc : ℝ) * (y1 : ℝ) / (Q : ℝ)) =
      (((Q - (cc * ρc) % Q) % Q : ℕ) : ℝ) / (Q : ℝ) + n := by
  obtain ⟨m, hm'⟩ := Int.modEq_iff_dvd.1 hm
  have hy1' : y1 = (ρc : ℤ) + (Q : ℤ) * m := by linarith
  have hy1 : (y1 : ℝ) = ρc + Q * m := by exact_mod_cast hy1'
  have hrQ : (cc * ρc) % Q < Q := Nat.mod_lt _ hQ
  have hk : cc * ρc = Q * (cc * ρc / Q) + (cc * ρc) % Q := (Nat.div_add_mod _ _).symm
  have hkR : (cc : ℝ) * ρc = Q * ((cc * ρc / Q : ℕ) : ℝ) + (((cc * ρc) % Q : ℕ) : ℝ) := by
    exact_mod_cast hk
  have hQr : (Q : ℝ) ≠ 0 := by
    have : (0 : ℝ) < Q := by exact_mod_cast hQ
    exact this.ne'
  generalize (cc * ρc) % Q = r at hrQ hk hkR ⊢
  generalize cc * ρc / Q = k at hk hkR
  by_cases h0 : r = 0
  · subst h0
    refine ⟨-(k : ℤ) - cc * m, ?_⟩
    have he : (Q - 0) % Q = 0 := by simp
    rw [he, div_add' _ _ _ hQr, ← neg_div]
    congr 1
    push_cast
    rw [hy1]
    simp only [Nat.cast_zero] at hkR
    linear_combination (-1 : ℝ) * hkR
  · refine ⟨-(k : ℤ) - cc * m - 1, ?_⟩
    have he : (Q - r) % Q = Q - r := Nat.mod_eq_of_lt (by omega)
    rw [he, div_add' _ _ _ hQr, ← neg_div]
    congr 1
    rw [Nat.cast_sub hrQ.le]
    push_cast
    rw [hy1]
    linear_combination (-1 : ℝ) * hkR

section Correct

variable {ν : ℕ} (D : CNFData ν) {M : ℕ} {cls : List (ℕ × ℕ)}

lemma mem_trips {L G : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ trips L M G cls ↔ (∃ u ∈ polUL M G, aTrip L M G u = t) ∨ (∃ c ∈ cls, gTrip L M c = t) := by
  unfold trips; simp [List.mem_append, List.mem_map]

lemma gTrip_fst (hMt : Matched D cls) {c : ℕ × ℕ} {y : ℤ × ℕ} (h2 : c.2 = y.2)
    (hm : (c.1 : ℤ) ≡ y.1 [ZMOD (y.2 : ℤ)]) (h0 : y.1 = 0 ↔ c.1 = 0) :
    (gTrip (cnfL D) M c).1 = gSpeed (2 * M) (cnfL D) cnfCC y := by
  unfold gTrip gSpeed
  simp only
  rw [ccOf_eq h2 hm h0, h2]

variable (hH : CnfHyp D M)
include hH

lemma hSof : CovSys M (2 * M) (cnfL D) (cnfS D) cnfCC :=
  cnf_covSys D hH.hw M hH.hπM hH.hq hH.hdiv

lemma trips_bound (hMt : Matched D cls) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ trips (cnfL D) M (cnfG D) cls) : t.2.1 < 2 * M + 1 ∧ t.2.2 < 2 * M + 1 := by
  have hM4 := hH.h4
  have hS := hSof D hH
  rcases mem_trips.1 ht with ⟨u, -, rfl⟩ | ⟨c, hc, rfl⟩
  · have := aSh_lt M (cnfG D) u hM4
    unfold aTrip; simp only; omega
  · obtain ⟨y, hy, h2, -, -⟩ := hMt.2 c hc
    obtain ⟨hQ2, hQM, -⟩ := hS.hQ y hy
    unfold gTrip; simp only
    have hQ : 0 < c.2 := by omega
    have := Nat.mod_lt (c.2 - (ccOf c.1 c.2 * c.1) % c.2) hQ
    omega

lemma mem_runsF (hMt : Matched D cls) {x : Run} :
    x ∈ runsF (cnfL D) M (cnfG D) cls ↔ x ∈ trips (cnfL D) M (cnfG D) cls := by
  unfold runsF
  rw [List.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [dedupL_mem, List.mem_map] at hc
    obtain ⟨t, ht, rfl⟩ := hc
    obtain ⟨h1, h2⟩ := trips_bound D hH hMt ht
    rw [decT_codeT h1 h2]; exact ht
  · intro hx
    obtain ⟨h1, h2⟩ := trips_bound D hH hMt hx
    refine ⟨codeT (2 * M + 1) x, ?_, decT_codeT h1 h2⟩
    rw [dedupL_mem]
    exact List.mem_map.2 ⟨x, hx, rfl⟩

lemma trips_speed_mem (hMt : Matched D cls) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ trips (cnfL D) M (cnfG D) cls) : t.1 ∈ shInst D M := by
  unfold shInst sInst
  rcases mem_trips.1 ht with ⟨u, hu, rfl⟩ | ⟨c, hc, rfl⟩
  · apply Finset.mem_union_left
    exact Finset.mem_image.2 ⟨u, mem_polUL.1 hu, rfl⟩
  · obtain ⟨y, hy, h2, hm, h0⟩ := hMt.2 c hc
    apply Finset.mem_union_right
    exact Finset.mem_image.2 ⟨y, hy, (gTrip_fst D hMt h2 hm h0).symm⟩

lemma speed_trips (hMt : Matched D cls) {v : ℕ} (hv : v ∈ shInst D M) :
    ∃ t ∈ trips (cnfL D) M (cnfG D) cls, t.1 = v := by
  unfold shInst sInst at hv
  rcases Finset.mem_union.1 hv with h | h
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
    exact ⟨aTrip (cnfL D) M (cnfG D) u, mem_trips.2 (Or.inl ⟨u, mem_polUL.2 hu, rfl⟩), rfl⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨c, hc, h2, hm, h0⟩ := hMt.1 y hy
    exact ⟨gTrip (cnfL D) M c, mem_trips.2 (Or.inr ⟨c, hc, rfl⟩), gTrip_fst D hMt h2 hm h0⟩

lemma trips_inj (hMt : Matched D cls) {t t' : ℕ × ℕ × ℕ}
    (ht : t ∈ trips (cnfL D) M (cnfG D) cls) (ht' : t' ∈ trips (cnfL D) M (cnfG D) cls)
    (h : t.1 = t'.1) : t = t' := by
  have hS := hSof D hH
  have hD1 : 1 ≤ 2 * M := by have := hH.h4; omega
  rcases mem_trips.1 ht with ⟨u, hu, rfl⟩ | ⟨c, hc, rfl⟩ <;>
    rcases mem_trips.1 ht' with ⟨u', hu', rfl⟩ | ⟨c', hc', rfl⟩
  · have : u = u' := Nat.eq_of_mul_eq_mul_left hS.hL h
    subst this; rfl
  · obtain ⟨y, hy, h2, hm, h0⟩ := hMt.2 c' hc'
    exfalso
    rw [gTrip_fst D hMt h2 hm h0] at h
    exact gSpeed_ne_anchor hS hy u h
  · obtain ⟨y, hy, h2, hm, h0⟩ := hMt.2 c hc
    exfalso
    rw [gTrip_fst D hMt h2 hm h0] at h
    exact gSpeed_ne_anchor hS hy u' h.symm
  · obtain ⟨y, hy, h2, hm, h0⟩ := hMt.2 c hc
    obtain ⟨y', hy', h2', hm', h0'⟩ := hMt.2 c' hc'
    rw [gTrip_fst D hMt h2 hm h0, gTrip_fst D hMt h2' hm' h0'] at h
    obtain ⟨hq, hcc⟩ := gSpeed_inj hS hD1 hy hy' h
    have hcq : c.2 = c'.2 := by rw [h2, h2', hq]
    have hcc' : ccOf c.1 c.2 = ccOf c'.1 c'.2 := by
      rw [ccOf_eq h2 hm h0, ccOf_eq h2' hm' h0', hcc]
    have hc1 : (c.1 : ℤ) ≡ c'.1 [ZMOD (c.2 : ℤ)] := by
      have e1 := hS.hcons y hy y' hy' hq hcc
      have hm'' : (c'.1 : ℤ) ≡ y'.1 [ZMOD (y.2 : ℤ)] := by rw [hq]; exact hm'
      rw [h2]
      exact hm.trans (e1.trans hm''.symm)
    have hc2 : c.1 % c.2 = c'.1 % c.2 := by
      have : (c.1 : ℤ) % (c.2 : ℤ) = (c'.1 : ℤ) % (c.2 : ℤ) := hc1
      exact_mod_cast this
    have hc2' : c.1 % c'.2 = c'.1 % c'.2 := by rw [← hcq]; exact hc2
    have hmul : (ccOf c'.1 c'.2 * c.1) % c'.2 = (ccOf c'.1 c'.2 * c'.1) % c'.2 := by
      rw [Nat.mul_mod, hc2', ← Nat.mul_mod]
    unfold gTrip
    rw [hcq] at hcc'
    rw [hcq, hcc', hmul]

lemma trips_shift (hMt : Matched D cls) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ trips (cnfL D) M (cnfG D) cls) :
    ∃ n : ℤ, shShift D M t.1 = shiftOf t + n := by
  have hS := hSof D hH
  have hD1 : 1 ≤ 2 * M := by have := hH.h4; omega
  rcases mem_trips.1 ht with ⟨u, hu, rfl⟩ | ⟨c, hc, rfl⟩
  · have hu' := mem_polUL.1 hu
    have h1 : shShift D M (cnfL D * u) = polSh M (bSet (cnfG D)) u :=
      sShift_anchor hS hu'
    obtain ⟨n, hn⟩ := aSh_spec M (cnfG D) u hH.h4
    refine ⟨n, ?_⟩
    show shShift D M (cnfL D * u) = _
    rw [h1, hn]; rfl
  · obtain ⟨y, hy, h2, hm, h0⟩ := hMt.2 c hc
    have hsp := gTrip_fst D (M := M) hMt h2 hm h0
    obtain ⟨n1, hn1⟩ := sShift_gadget (U := polU M (bSet (cnfG D)))
      (sh := polSh M (bSet (cnfG D))) hS hD1 hy
    have hQ : 0 < c.2 := by have := (hS.hQ y hy).1; omega
    obtain ⟨n2, hn2⟩ := shift_arith c.2 (cnfCC y) c.1 y.1 hQ (by simpa [h2] using hm)
    refine ⟨n1 + n2, ?_⟩
    have e1 : shShift D M (gTrip (cnfL D) M c).1 =
        sShift (polU M (bSet (cnfG D))) (polSh M (bSet (cnfG D))) (cnfL D) (2 * M) cnfCC
          (cnfS D) (gSpeed (2 * M) (cnfL D) cnfCC y) := by
      rw [hsp]; rfl
    rw [e1, hn1]
    have e2 : shiftOf (gTrip (cnfL D) M c) = (((c.2 - (ccOf c.1 c.2 * c.1) % c.2) % c.2 : ℕ) : ℝ) /
        (c.2 : ℝ) := rfl
    rw [e2, ccOf_eq h2 hm h0, ← h2]
    rw [hn2]
    push_cast
    ring

end Correct

end ShiftedNP

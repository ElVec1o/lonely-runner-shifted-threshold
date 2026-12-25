import LRSpectrumFull.ShiftedNP.Verify
import LRSpectrumFull.ShiftedHardness.ShiftCNFParams

/-!
# Bridge: the compiled Route R instance is a rational instance of `SHLONELY1`

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  A continuous-integration build of this file is pending (see the repository README).

`ShiftedHardness.cnf_shifted` (compiled) is about a `Finset ℕ` of speeds and real shifts `shShift D M`.
Here: every value of `shShift D M` is rational modulo `ℤ` (`isRat_shShift`), so the Route R instance is an
instance `shList D M : List Run` of the problem `SHLONELY1` (threshold `1/(n+1)`), defined WITHOUT reference to
satisfiability.  Result (`shList_iff`): for every `D : CNFData ν` and `M` with `CnfHyp D M`,

  `Sat D.Φ ↔ shList D M ∈ SHLONELY1`,   and   `(shList D M).length + 1 = M`.

Not formalised here: that `D, M ↦ shList D M` is computable in polynomial time (`shList` uses `Classical.choose`),
bit lengths, NP-hardness of the source problem.
-/

open Finset LonelyNP LonelyNPRegime ShiftedHardness

namespace ShiftedNP

/-- `s = a / b + n` with `a, b` natural, `b > 0`, `n` an integer. -/
def IsRat (s : ℝ) : Prop := ∃ (z : ℤ) (Q : ℕ), 0 < Q ∧ s = (z : ℝ) / Q

lemma isRat_norm {s : ℝ} (h : IsRat s) : ∃ (a b : ℕ) (n : ℤ), 0 < b ∧ s = (a : ℝ) / b + n := by
  obtain ⟨z, Q, hQ, rfl⟩ := h
  have hQz : (Q : ℤ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hnn : 0 ≤ z % (Q : ℤ) := Int.emod_nonneg _ hQz
  have hz : ((z % (Q : ℤ)).toNat : ℤ) = z % (Q : ℤ) := Int.toNat_of_nonneg hnn
  refine ⟨(z % (Q : ℤ)).toNat, Q, z / (Q : ℤ), hQ, ?_⟩
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have e : (z : ℝ) = ((z % (Q : ℤ) : ℤ) : ℝ) + Q * ((z / (Q : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv z (Q : ℤ)).symm
  have e2 : (((z % (Q : ℤ)).toNat : ℕ) : ℝ) = ((z % (Q : ℤ) : ℤ) : ℝ) := by exact_mod_cast hz
  rw [e2]
  conv_lhs => rw [e]
  field_simp

lemma isRat_polSh (M : ℕ) (hM : 0 < M) (B : Finset ℕ) (v : ℕ) : IsRat (polSh M B v) := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold polSh
  split_ifs
  · refine ⟨(M : ℤ) + 1, 2 * M, by omega, ?_⟩
    push_cast; field_simp
  · refine ⟨-1, M, hM, ?_⟩
    push_cast; ring
  · exact ⟨1, 4, by norm_num, by norm_num⟩
  · exact ⟨0, 1, by norm_num, by norm_num⟩

lemma isRat_gShift {N D L : ℕ} {S : Finset (ℤ × ℕ)} {cc : ℤ × ℕ → ℕ} (hS : CovSys N D L S cc)
    (v : ℕ) : IsRat (gShift D L cc S v) := by
  unfold gShift
  split_ifs with h
  · have hy := (Classical.choose_spec h).1
    have hQ := (hS.hQ _ hy).1
    refine ⟨-((cc (Classical.choose h) : ℤ) * (Classical.choose h).1),
      (Classical.choose h).2, by omega, ?_⟩
    push_cast; ring
  · exact ⟨0, 1, by norm_num, by norm_num⟩

lemma isRat_shShift {ν : ℕ} (D : CNFData ν) {M : ℕ} (hH : CnfHyp D M) (v : ℕ) :
    IsRat (shShift D M v) := by
  have hS := cnf_covSys D hH.hw M hH.hπM hH.hq hH.hdiv
  have hM : 0 < M := by have := hH.h4; omega
  unfold shShift sShift
  split_ifs
  · exact isRat_polSh M hM _ _
  · exact isRat_gShift hS v

/-! ## The list -/

open Classical in
/-- The runner of speed `v`: its rational shift, chosen modulo `ℤ`. -/
noncomputable def shRun {ν : ℕ} (D : CNFData ν) (M : ℕ) (v : ℕ) : Run :=
  if h : IsRat (shShift D M v) then
    (v, Classical.choose (isRat_norm h), Classical.choose (Classical.choose_spec (isRat_norm h)))
  else (v, 0, 1)

/-- **The Route R instance as a list of rational runners** (no mention of satisfiability). -/
noncomputable def shList {ν : ℕ} (D : CNFData ν) (M : ℕ) : List Run :=
  (shInst D M).toList.map (shRun D M)

lemma shRun_spec {ν : ℕ} (D : CNFData ν) {M : ℕ} (hH : CnfHyp D M) (v : ℕ) :
    (shRun D M v).1 = v ∧ 0 < (shRun D M v).2.2 ∧
      ∃ n : ℤ, shShift D M v = shiftOf (shRun D M v) + n := by
  have h := isRat_shShift D hH v
  unfold shRun
  rw [dif_pos h]
  obtain ⟨n, hb, hn⟩ := Classical.choose_spec (Classical.choose_spec (isRat_norm h))
  exact ⟨rfl, hb, n, by unfold shiftOf; simpa using hn⟩

lemma shList_wf {ν : ℕ} (D : CNFData ν) {M : ℕ} (hH : CnfHyp D M) : WFR (shList D M) := by
  obtain ⟨-, hpos, -, -⟩ := cnf_shifted D hH
  refine ⟨?_, ?_⟩
  · unfold shList
    rw [List.map_map]
    have h2 : (fun x : Run => x.1) ∘ (shRun D M) = fun v => v := by
      funext v; exact (shRun_spec D hH v).1
    rw [show (fun x : Run => x.1) ∘ shRun D M = fun v => v from h2]
    simpa using Finset.nodup_toList (shInst D M)
  · intro r hr
    unfold shList at hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
    have hv' : v ∈ shInst D M := by simpa using hv
    obtain ⟨h1, h2, -⟩ := shRun_spec D hH v
    exact ⟨by rw [h1]; exact hpos v hv', h2⟩

lemma shList_length {ν : ℕ} (D : CNFData ν) (M : ℕ) : (shList D M).length = (shInst D M).card := by
  unfold shList; simp

/-- Shift by integers does not change loneliness. -/
lemma lonelyS_iff_slonely {ν : ℕ} (D : CNFData ν) {M : ℕ} (hH : CnfHyp D M) (δ : ℝ) :
    LonelyS (shInst D M) (shShift D M) δ ↔ SLonely (shList D M) δ := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, fun r hr => ?_⟩
    unfold shList at hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
    have hv' : v ∈ shInst D M := by simpa using hv
    obtain ⟨h1, -, n, hn⟩ := shRun_spec D hH v
    have := ht v hv'
    rw [hn, ← add_assoc] at this
    rw [h1]
    have e : t * (v : ℝ) + shiftOf (shRun D M v) + n = (t * v + shiftOf (shRun D M v)) + n := by ring
    rw [e, dist1_add_int] at this
    exact this
  · rintro ⟨t, ht⟩
    refine ⟨t, fun v hv => ?_⟩
    have hr : shRun D M v ∈ shList D M := by
      unfold shList; exact List.mem_map.2 ⟨v, by simpa using hv, rfl⟩
    obtain ⟨h1, -, n, hn⟩ := shRun_spec D hH v
    have := ht _ hr
    rw [h1] at this
    rw [hn]
    have e : t * (v : ℝ) + (shiftOf (shRun D M v) + n) = (t * v + shiftOf (shRun D M v)) + n := by ring
    rw [e, dist1_add_int]
    exact this

/-- **Reduction correctness for the problem set `SHLONELY1`** (Route R, rational form). -/
theorem shList_iff {ν : ℕ} (D : CNFData ν) {M : ℕ} (hH : CnfHyp D M) :
    (shList D M).length + 1 = M ∧ (Sat D.Φ ↔ shList D M ∈ SHLONELY1) := by
  obtain ⟨hc, -, hyes, hno⟩ := cnf_shifted D hH
  have hlen : (shList D M).length + 1 = M := by rw [shList_length]; exact hc
  refine ⟨hlen, ?_⟩
  have hM : ((shList D M).length + 1 : ℕ) = M := hlen
  have hthr : (((1 : ℕ) : ℝ)) / (((shList D M).length + 1 : ℕ) : ℝ) = 1 / (M : ℝ) := by
    rw [hM]; simp
  have hM4 : (0 : ℝ) < M := by have := hH.h4; positivity
  constructor
  · intro hs
    refine ⟨shList_wf D hH, by show 0 < (shList D M).length + 1; omega, ?_⟩
    show SLonely (shList D M) _
    rw [hthr]
    exact (lonelyS_iff_slonely D hH _).1 (hyes hs).1
  · rintro ⟨-, -, hl⟩
    by_contra hns
    have h1 : SLonely (shList D M) (1 / (M : ℝ)) := by rw [← hthr]; exact hl
    have h2 : SLonely (shList D M) (1 / (M : ℝ) - 1 / (4 * (M : ℝ) ^ 2)) := by
      obtain ⟨t, ht⟩ := h1
      refine ⟨t, fun x hx => le_trans ?_ (ht x hx)⟩
      have : (0 : ℝ) < 1 / (4 * (M : ℝ) ^ 2) := by positivity
      linarith
    exact hno hns ((lonelyS_iff_slonely D hH _).2 h2)

end ShiftedNP

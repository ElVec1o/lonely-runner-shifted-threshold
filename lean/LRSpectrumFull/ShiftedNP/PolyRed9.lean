import Mathlib
import LRSpectrumFull.ShiftedNP.PolyRed8

/-!
# Link 2e: `runsF_correct`

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  CI build pending.

For `D : CNFData ν`, `CnfHyp D M` and a list `cls` matching the class system of `D`:
`runsF (cnfL D) M (cnfG D) cls ∈ SHLONELY1 ↔ Sat D.Φ`.  The list `runsF` involves no choice;
the comparison is with the existing `shList D M` through `shlonely1_congr`.
-/

open Finset LonelyNP LonelyNPRegime ShiftedHardness LonelyCx

namespace ShiftedNP

section Final

variable {ν : ℕ} (D : CNFData ν) {M : ℕ} {cls : List (ℕ × ℕ)} (hH : CnfHyp D M)
include hH

lemma trips_den_pos (hMt : Matched D cls) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ trips (cnfL D) M (cnfG D) cls) : 0 < t.2.2 := by
  have hS := hSof D hH
  rcases mem_trips.1 ht with ⟨u, -, rfl⟩ | ⟨c, hc, rfl⟩
  · exact aSh_den_pos M (cnfG D) u hH.h4
  · obtain ⟨y, hy, h2, -, -⟩ := hMt.2 c hc
    have := (hS.hQ y hy).1
    show 0 < c.2
    omega

lemma runsF_speed_nodup (hMt : Matched D cls) :
    ((runsF (cnfL D) M (cnfG D) cls).map (fun x => x.1)).Nodup := by
  unfold runsF
  rw [List.map_map]
  apply (dedupL_nodup _).map_on
  intro c hc c' hc' h
  rw [dedupL_mem, List.mem_map] at hc hc'
  obtain ⟨t, ht, rfl⟩ := hc
  obtain ⟨t', ht', rfl⟩ := hc'
  obtain ⟨b1, b2⟩ := trips_bound D hH hMt ht
  obtain ⟨b1', b2'⟩ := trips_bound D hH hMt ht'
  simp only [Function.comp] at h
  rw [decT_codeT b1 b2, decT_codeT b1' b2'] at h
  rw [trips_inj D hH hMt ht ht' h]

theorem runsF_correct (hMt : Matched D cls) :
    runsF (cnfL D) M (cnfG D) cls ∈ SHLONELY1 ↔ Sat D.Φ := by
  obtain ⟨-, hiff⟩ := shList_iff D hH
  have hnd := runsF_speed_nodup D hH hMt
  have hmem := fun x => mem_runsF D hH hMt (x := x)
  have hset : ((runsF (cnfL D) M (cnfG D) cls).map (fun x => x.1)).toFinset = shInst D M := by
    ext v
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact trips_speed_mem D hH hMt ((hmem x).1 hx)
    · intro hv
      obtain ⟨t, ht, rfl⟩ := speed_trips D hH hMt hv
      exact ⟨t, (hmem t).2 ht, rfl⟩
  have hlenF : (runsF (cnfL D) M (cnfG D) cls).length = (shInst D M).card := by
    rw [← hset, List.toFinset_card_of_nodup hnd, List.length_map]
  have hwf : WFR (runsF (cnfL D) M (cnfG D) cls) := by
    refine ⟨hnd, fun x hx => ⟨?_, ?_⟩⟩
    · exact (cnf_shifted D hH).2.1 x.1 (trips_speed_mem D hH hMt ((hmem x).1 hx))
    · exact trips_den_pos D hH hMt ((hmem x).1 hx)
  have hw2 := shList_wf D hH
  have hlen : (runsF (cnfL D) M (cnfG D) cls).length = (shList D M).length := by
    rw [hlenF, shList_length]
  have h12 : ∀ x ∈ runsF (cnfL D) M (cnfG D) cls, ∃ y ∈ shList D M, y.1 = x.1 ∧
      ∃ n : ℤ, shiftOf x = shiftOf y + n := by
    intro x hx
    have hxt := (hmem x).1 hx
    have hv := trips_speed_mem D hH hMt hxt
    obtain ⟨n1, hn1⟩ := trips_shift D hH hMt hxt
    obtain ⟨hs1, -, n2, hn2⟩ := shRun_spec D hH x.1
    refine ⟨shRun D M x.1, ?_, hs1, n2 - n1, ?_⟩
    · unfold shList; exact List.mem_map.2 ⟨x.1, by simpa using hv, rfl⟩
    · push_cast; linarith
  have h21 : ∀ y ∈ shList D M, ∃ x ∈ runsF (cnfL D) M (cnfG D) cls, x.1 = y.1 ∧
      ∃ n : ℤ, shiftOf y = shiftOf x + n := by
    intro y hy
    unfold shList at hy
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
    have hv' : v ∈ shInst D M := by simpa using hv
    obtain ⟨t, ht, hts⟩ := speed_trips D hH hMt hv'
    obtain ⟨n1, hn1⟩ := trips_shift D hH hMt ht
    obtain ⟨hs1, -, n2, hn2⟩ := shRun_spec D hH v
    refine ⟨t, (hmem t).2 ht, ?_, n1 - n2, ?_⟩
    · rw [hts, hs1]
    · rw [hts] at hn1
      push_cast; linarith
  exact (shlonely1_congr hwf hw2 hlen h12 h21).trans hiff.symm

end Final

end ShiftedNP

open ShiftedNP in
#print axioms runsF_correct

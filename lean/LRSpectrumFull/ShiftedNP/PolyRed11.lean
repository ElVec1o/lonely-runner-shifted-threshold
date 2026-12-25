import Mathlib
import LRSpectrumFull.ShiftedNP.PolyRed10

/-!
# Link 2g: hypotheses `CnfHyp`, `cnfG = Gq`, and `redF_correct`

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  CI build pending.
-/

open Finset LonelyNP LonelyNPRegime ShiftedHardness LonelyCx
open LonelyCxGap hiding Lit Form SatL

namespace ShiftedNP

lemma code_inj {K a b a' b' : ℕ} (hb : b < K) (hb' : b' < K) (h : a * K + b = a' * K + b') :
    a = a' ∧ b = b' := by
  have hK : 0 < K := by omega
  have e1 : (a * K + b) % K = b := by
    rw [Nat.mul_add_mod_self_right]; exact Nat.mod_eq_of_lt hb
  have e1' : (a' * K + b') % K = b' := by
    rw [Nat.mul_add_mod_self_right]; exact Nat.mod_eq_of_lt hb'
  have e2 : (a * K + b) / K = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hb, zero_add]
  have e2' : (a' * K + b') / K = a' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hb', zero_add]
  rw [h] at e1 e2
  exact ⟨e2.symm.trans e2', e1.symm.trans e1'⟩

section Hyp

variable {C : ℕ} {φ : List (List Lit)} (hC : 8 ≤ C) (hwf : WF C φ)

lemma card_clauseOf' {cl : List Lit} (hnd : (cl.map Prod.fst).Nodup) (hlt : ∀ l ∈ cl, l.1 < C) :
    (clauseOf C cl).card = cl.length := by
  have h1 := Finset.card_image_of_injOn (injC C cl)
  rw [clauseOf_image hlt, List.toFinset_card_of_nodup (List.Nodup.of_map _ hnd)] at h1
  exact h1.symm

lemma Tq_le_Mq : Tq C φ ≤ Mq C φ := by
  unfold Mq
  rw [nclog_eq 2 _ (le_refl 2)]
  exact Nat.le_pow_clog (by norm_num) _

lemma cnfG_eq : cnfG (Dof C hC φ hwf) = Gq C φ := by
  have hM := matched_clsq hC hwf
  have hbound : ∀ y ∈ cnfS (Dof C hC φ hwf), y.2 < Kb C ∧ cnfCC y < Kb C := by
    intro y hy
    have hcc := cnfCC_spec (Dof C hC φ hwf) hy
    have hQ : y.2 < Kb C := by
      rcases cnfS_cases _ hy with ⟨i, rfl⟩ | ⟨i, r, -, -, rfl⟩ | ⟨Cl, hCl, rfl⟩
      · show pr C i.val < _
        have := pr_le_bN C i.val i.2
        unfold Kb; omega
      · show pr C i.val < _
        have := pr_le_bN C i.val i.2
        unfold Kb; omega
      · obtain ⟨cl, hcl, rfl⟩ := mem_formSet.1 hCl
        show (Dof C hC φ hwf).qC (clauseOf C cl) < _
        obtain ⟨_, h3, hnd, hlt⟩ := hwf.2 cl hcl
        rw [qC_eq hC hwf hcl]
        have := qL_le_QB hlt h3
        unfold Kb; omega
    exact ⟨hQ, lt_trans hcc.2.1 hQ⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * Kb C + p.2)
      (((cnfS (Dof C hC φ hwf)).image (fun y => (y.2, cnfCC y)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro a ha b hb hab
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    have := code_inj (hbound y hy).2 (hbound y' hy').2 hab
    exact Prod.ext this.1 this.2
  have hset : ((clsq C φ).map (gcode C)).toFinset =
      ((cnfS (Dof C hC φ hwf)).image (fun y => (y.2, cnfCC y))).image
        (fun p : ℕ × ℕ => p.1 * Kb C + p.2) := by
    ext z
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨y, hy, h2, hm, h0⟩ := hM.2 c hc
      refine ⟨(y.2, cnfCC y), ⟨y, hy, rfl⟩, ?_⟩
      unfold gcode
      rw [ccOf_eq h2 hm h0, h2]
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨c, hc, h2, hm, h0⟩ := hM.1 y hy
      refine ⟨c, hc, ?_⟩
      unfold gcode
      rw [ccOf_eq h2 hm h0, h2]
  unfold cnfG Gq
  rw [← Finset.card_image_of_injOn hinj, ← hset, ← List.toFinset_card_of_nodup (dedupL_nodup _),
    dedupL_toFinset]

lemma hyp_clsq (hw2 : ∀ cl ∈ φ, 2 ≤ cl.length) : CnfHyp (Dof C hC φ hwf) (Mq C φ) := by
  have hT := Tq_le_Mq (C := C) (φ := φ)
  unfold Tq at hT
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Cl hCl
    obtain ⟨cl, hcl, rfl⟩ := mem_formSet.1 hCl
    obtain ⟨_, _, hnd, hlt⟩ := hwf.2 cl hcl
    rw [card_clauseOf' hnd hlt]
    exact hw2 cl hcl
  · intro i
    show pr C i.val + 1 ≤ _
    have := pr_le_bN C i.val i.2
    omega
  · intro Cl hCl
    obtain ⟨cl, hcl, rfl⟩ := mem_formSet.1 hCl
    obtain ⟨_, h3, hnd, hlt⟩ := hwf.2 cl hcl
    rw [qC_eq hC hwf hcl]
    have := qL_le_QB hlt h3
    omega
  · intro i hd
    have hd' : (Dof C hC φ hwf).π i ∣ 2 ^ nclog 2 (Tq C φ) := hd
    have h1 := ((Dof C hC φ hwf).hprime i).dvd_of_dvd_pow hd'
    have h2 := (Nat.prime_dvd_prime_iff_eq ((Dof C hC φ hwf).hprime i) Nat.prime_two).1 h1
    have := (Dof C hC φ hwf).hge3 i
    omega
  · rw [cnfG_eq hC hwf]
    omega
  · omega

include hC hwf in
theorem redF_correct (hw2 : ∀ cl ∈ φ, 2 ≤ cl.length) : redF C φ ∈ SHLONELY1 ↔ ShiftedNP.SatL φ := by
  have hH := hyp_clsq hC hwf hw2
  have hMt := matched_clsq hC hwf
  have h := runsF_correct (Dof C hC φ hwf) hH hMt
  unfold redF
  rw [Lq_eq hC hwf, ← cnfG_eq hC hwf]
  rw [h]
  exact LonelyCxGap.satL_iff hwf

end Hyp

end ShiftedNP

open ShiftedNP in
#print axioms redF_correct

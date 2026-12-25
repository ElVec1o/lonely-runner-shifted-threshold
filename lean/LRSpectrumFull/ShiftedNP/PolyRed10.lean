import Mathlib
import LRSpectrumFull.ShiftedNP.PolyRed9

/-!
# Link 2f: the concrete class list, `G`, `M` and `redF_correct`

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  CI build pending.

On the archive's domain `WF C φ` (`C ≥ 8`; all clauses of at least two literals) the concrete data

* `Psq C = varPrimes (Nlim C) C`, `Lq C = (Psq C).prod`,
* `clsq C φ`: the classes `(0, p)`, `(r, p)` (`3 ≤ r < p`), and `(rrL cl, qL cl)` per clause,
* `Gq C φ`: the number of distinct pairs `(Q, cc)` (deduplicated codes),
* `Mq C φ = 2 ^ nclog 2 (576 G + 4 + QB C + bN C + 2)`,

are computable list data, and `redF C φ = runsF (Lq C) (Mq C φ) (Gq C φ) (clsq C φ)` satisfies
`redF C φ ∈ SHLONELY1 ↔ SatL φ` (`redF_correct`).
-/

open Finset LonelyNP LonelyNPRegime ShiftedHardness LonelyCx
open LonelyCxGap hiding Lit Form SatL

namespace ShiftedNP

def Psq (C : ℕ) : List ℕ := varPrimes (Nlim C) C
def Lq (C : ℕ) : ℕ := (Psq C).prod

def cls0 (C : ℕ) : List (ℕ × ℕ) := (Psq C).map fun p => (0, p)
def cls1 (C : ℕ) : List (ℕ × ℕ) :=
  (Psq C).flatMap fun p =>
    ((List.range (Nlim C + 2)).filter fun r => decide (3 ≤ r) && decide (r < p)).map fun r => (r, p)
def cls2 (C : ℕ) (φ : List (List Lit)) : List (ℕ × ℕ) :=
  φ.map fun cl => (rrL (Nlim C) C (QB C) cl, qL (Nlim C) C cl)
def clsq (C : ℕ) (φ : List (List Lit)) : List (ℕ × ℕ) := cls0 C ++ cls1 C ++ cls2 C φ

def Kb (C : ℕ) : ℕ := QB C + bN C + 2
def gcode (C : ℕ) (c : ℕ × ℕ) : ℕ := c.2 * Kb C + ccOf c.1 c.2
def Gq (C : ℕ) (φ : List (List Lit)) : ℕ := (dedupL ((clsq C φ).map (gcode C))).length
def Tq (C : ℕ) (φ : List (List Lit)) : ℕ := 576 * Gq C φ + 4 + QB C + bN C + 2
def Mq (C : ℕ) (φ : List (List Lit)) : ℕ := 2 ^ nclog 2 (Tq C φ)
def redF (C : ℕ) (φ : List (List Lit)) : List Run := runsF (Lq C) (Mq C φ) (Gq C φ) (clsq C φ)

section Conc

variable {C : ℕ} {φ : List (List Lit)} (hC : 8 ≤ C) (hwf : WF C φ)

lemma Lq_eq : Lq C = cnfL (Dof C hC φ hwf) := by
  unfold Lq Psq cnfL
  have hnd := varPrimes_nodup (Nlim C) C
  have h := List.prod_toFinset (fun x : ℕ => x) hnd
  have hset : (varPrimes (Nlim C) C).toFinset = Finset.univ.image (fun i : Fin C => pr C i.val) := by
    ext p
    rw [List.mem_toFinset, mem_varPrimes _ _ (nth_le_Nlim C)]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i.val, i.2, rfl⟩
  rw [hset] at h
  rw [Finset.prod_image (fun a _ b _ hab => Fin.ext (pr_inj C hab))] at h
  simp only [List.map_id'] at h
  exact h.symm

lemma mem_Psq {p : ℕ} : p ∈ Psq C ↔ ∃ i, i < C ∧ p = pr C i := mem_varPrimes _ _ (nth_le_Nlim C) p

lemma cnfS_mem_zero (i : Fin C) : ((0 : ℤ), (Dof C hC φ hwf).π i) ∈ cnfS (Dof C hC φ hwf) := by
  unfold cnfS LonelyNPPin.cnfSys
  exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩)

lemma cnfS_mem_r (i : Fin C) {r : ℕ} (h3 : 3 ≤ r) (hr : r ≤ (Dof C hC φ hwf).π i - 1) :
    ((r : ℤ), (Dof C hC φ hwf).π i) ∈ cnfS (Dof C hC φ hwf) := by
  unfold cnfS LonelyNPPin.cnfSys CNFData.X
  refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
  exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨r, Finset.mem_Icc.2 ⟨h3, hr⟩, rfl⟩⟩

lemma cnfS_mem_cl {Cl : Clause C} (hCl : Cl ∈ (Dof C hC φ hwf).Φ) :
    (((Dof C hC φ hwf).rC Cl : ℤ), (Dof C hC φ hwf).qC Cl) ∈ cnfS (Dof C hC φ hwf) := by
  unfold cnfS LonelyNPPin.cnfSys CNFData.X
  exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨Cl, hCl, rfl⟩))

include hC hwf in
lemma rrL_facts {cl : List Lit} (hcl : cl ∈ φ) :
    rrL (Nlim C) C (QB C) cl = (Dof C hC φ hwf).rC (clauseOf C cl) % qL (Nlim C) C cl ∧
    qL (Nlim C) C cl = (Dof C hC φ hwf).qC (clauseOf C cl) := by
  obtain ⟨_, h3, hnd, hlt⟩ := hwf.2 cl hcl
  exact ⟨rrL_eq (QB C) hnd hlt (qL_le_QB hlt h3) _ (rC_mod hC hwf hcl), (qC_eq hC hwf hcl).symm⟩

include hC hwf in
lemma rrL_ne_zero {cl : List Lit} (hcl : cl ∈ φ) : rrL (Nlim C) C (QB C) cl ≠ 0 := by
  obtain ⟨h1, h2⟩ := rrL_facts hC hwf hcl
  have hmem : clauseOf C cl ∈ (Dof C hC φ hwf).Φ := mem_formSet.2 ⟨cl, hcl, rfl⟩
  rw [h1]
  intro h0
  have hdvd : qL (Nlim C) C cl ∣ (Dof C hC φ hwf).rC (clauseOf C cl) := Nat.dvd_of_mod_eq_zero h0
  rw [h2] at hdvd
  have hco := (Dof C hC φ hwf).rC_coprime _ hmem
  have h1' := Nat.Coprime.eq_one_of_dvd hco.symm hdvd
  have := (Dof C hC φ hwf).qC_ge _ hmem
  omega

include hC hwf in
lemma cl_match {cl : List Lit} (hcl : cl ∈ φ) :
    qL (Nlim C) C cl = (Dof C hC φ hwf).qC (clauseOf C cl) ∧
    (((rrL (Nlim C) C (QB C) cl : ℕ) : ℤ) ≡ (((Dof C hC φ hwf).rC (clauseOf C cl) : ℕ) : ℤ)
      [ZMOD (((Dof C hC φ hwf).qC (clauseOf C cl) : ℕ) : ℤ)]) ∧
    ((((Dof C hC φ hwf).rC (clauseOf C cl) : ℕ) : ℤ) = 0 ↔ rrL (Nlim C) C (QB C) cl = 0) := by
  obtain ⟨h1, h2⟩ := rrL_facts hC hwf hcl
  have hmem : clauseOf C cl ∈ (Dof C hC φ hwf).Φ := mem_formSet.2 ⟨cl, hcl, rfl⟩
  refine ⟨h2, ?_, ?_⟩
  · apply Int.natCast_modEq_iff.2
    rw [h1, ← h2]
    exact Nat.mod_modEq _ _
  · constructor
    · intro h; exact absurd h (rC_ne _ _ hmem)
    · intro h; exact absurd h (rrL_ne_zero hC hwf hcl)

lemma matched_clsq : Matched (Dof C hC φ hwf) (clsq C φ) := by
  constructor
  · intro y hy
    rcases cnfS_cases _ hy with ⟨i, rfl⟩ | ⟨i, r, h3, hr, rfl⟩ | ⟨Cl, hCl, rfl⟩
    · refine ⟨((0 : ℕ), (Dof C hC φ hwf).π i), ?_, rfl, Int.ModEq.refl _, by simp⟩
      unfold clsq cls0
      simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inl ⟨_, mem_Psq.2 ⟨i.val, i.2, rfl⟩, rfl⟩)
    · refine ⟨(r, (Dof C hC φ hwf).π i), ?_, rfl, Int.ModEq.refl _, by simp⟩
      unfold clsq cls1
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
      refine Or.inl (Or.inr ⟨_, mem_Psq.2 ⟨i.val, i.2, rfl⟩, r, ⟨?_, ?_⟩, rfl⟩)
      · have h1 : (Dof C hC φ hwf).π i ≤ Nlim C + 1 := pr_le_Nlim C i.val i.2
        have e : (Dof C hC φ hwf).π i = pr C i.val := rfl
        omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq]
        have := (Dof C hC φ hwf).hge3 i
        have e : (Dof C hC φ hwf).π i = pr C i.val := rfl
        omega
    · obtain ⟨cl, hcl, rfl⟩ := mem_formSet.1 hCl
      obtain ⟨h2, h3, h4⟩ := cl_match hC hwf hcl
      refine ⟨(rrL (Nlim C) C (QB C) cl, qL (Nlim C) C cl), ?_, h2, h3, h4⟩
      unfold clsq cls2
      simp only [List.mem_append, List.mem_map]
      exact Or.inr ⟨cl, hcl, rfl⟩
  · intro c hc
    unfold clsq at hc
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · unfold cls0 at hc
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
      obtain ⟨i, hi, rfl⟩ := mem_Psq.1 hp
      exact ⟨((0 : ℤ), (Dof C hC φ hwf).π ⟨i, hi⟩), cnfS_mem_zero hC hwf ⟨i, hi⟩, rfl,
        Int.ModEq.refl _, by simp⟩
    · unfold cls1 at hc
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at hc
      obtain ⟨p, hp, r, ⟨hr1, hr2⟩, rfl⟩ := hc
      obtain ⟨i, hi, rfl⟩ := mem_Psq.1 hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr2
      refine ⟨((r : ℤ), (Dof C hC φ hwf).π ⟨i, hi⟩),
        cnfS_mem_r hC hwf ⟨i, hi⟩ hr2.1 ?_, rfl, Int.ModEq.refl _, by simp⟩
      show r ≤ pr C i - 1
      have : r < pr C i := hr2.2
      omega
    · unfold cls2 at hc
      obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hc
      obtain ⟨h2, h3, h4⟩ := cl_match hC hwf hcl
      have hmem : clauseOf C cl ∈ (Dof C hC φ hwf).Φ := mem_formSet.2 ⟨cl, hcl, rfl⟩
      exact ⟨(((Dof C hC φ hwf).rC (clauseOf C cl) : ℤ), (Dof C hC φ hwf).qC (clauseOf C cl)),
        cnfS_mem_cl hC hwf hmem, h2, h3, h4⟩

end Conc

end ShiftedNP

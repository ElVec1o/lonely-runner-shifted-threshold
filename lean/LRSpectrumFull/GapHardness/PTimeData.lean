/-
# The list-level formula data computes the formula data (P1, part 3).   STATUS: written, NOT compiled.

Port of `CxGap5b`/`CxGap5c` (`ν = C`) to `ν` variables and a separate gap factor `C`: variable `i < ν` has
the prime `pr C i`; offsets are all `1`.

* `WFg ν φ`                the domain: clauses non-empty, at most three literals, distinct variables `< ν`.
* `clauseOf ν`, `formSet ν` (reused from `CxGap5b`) turn the list formula into `Finset (Clause ν)`;
  `wfg_hne`, `wfg_hdist`, `wfg_hcl`, `wfg_card`, `satLG_iff`.
* `peLG_eq .. qLG_le`      the list-level clause data (`peL`, `psL`, `qL`) read off the sieve `NlimG C ν`.
* `rrLG_eq`                the searched residue is `r mod q`.
* `DofG`                   the formula data `cnfD ν C ..`.
* `qCG_eq`, `rCG_mod`, `c0LG_eq`, `cfunC_unaryG`, `yClG_eq`
* `YslG_mem`               **the exclusion list is the exclusion set** `Yset D (fun _ => 1)`.
* `famV_genG`              **the speed list computed from the data is the speed set** of `A.toGP`.
-/
import Mathlib
import LRSpectrumFull.CxGap5d
import LRSpectrumFull.GapHardness.G1Plain
import LRSpectrumFull.GapHardness.PTimeDefs

namespace GapHardness

open LonelyCx LonelyCxGap LonelyNP LonelyNPGap LonelyNPRegime LonelyNPGap2

/-! ## 1. The domain -/

/-- The domain: clauses non-empty, at most three literals, distinct variables, all `< ν`. -/
def WFg (ν : ℕ) (φ : Form) : Prop :=
  ∀ cl ∈ φ, cl ≠ [] ∧ cl.length ≤ 3 ∧ (cl.map Prod.fst).Nodup ∧ ∀ l ∈ cl, l.1 < ν

section Dom
variable {ν : ℕ} {φ : Form}

lemma wfg_hne (hwf : WFg ν φ) : ∀ Cl ∈ formSet ν φ, Cl.Nonempty := by
  intro Cl hCl
  obtain ⟨cl, hcl, rfl⟩ := mem_formSet.1 hCl
  obtain ⟨h1, _, _, h4⟩ := hwf cl hcl
  exact clauseOf_nonempty h1 h4

lemma wfg_hdist (hwf : WFg ν φ) :
    ∀ Cl ∈ formSet ν φ, ∀ l ∈ Cl, ∀ l' ∈ Cl, l.1 = l'.1 → l = l' := by
  intro Cl hCl
  obtain ⟨cl, hcl, rfl⟩ := mem_formSet.1 hCl
  exact clauseOf_dist (hwf cl hcl).2.2.1

lemma wfg_hcl (hwf : WFg ν φ) : ∀ Cl ∈ formSet ν φ, Cl.card ≤ 3 := by
  intro Cl hCl
  obtain ⟨cl, hcl, rfl⟩ := mem_formSet.1 hCl
  obtain ⟨_, h2, _, h4⟩ := hwf cl hcl
  exact (card_clauseOf_le h4).trans h2

lemma wfg_card (ν : ℕ) (φ : Form) : (formSet ν φ).card ≤ φ.length := by
  unfold formSet
  exact (List.toFinset_card_le _).trans (by rw [List.length_map])

theorem satLG_iff (hwf : WFg ν φ) : Sat (formSet ν φ) ↔ SatL φ := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun n => if h : n < ν then f ⟨n, h⟩ else false, fun cl hcl => ?_⟩
    obtain ⟨_, _, _, hlt⟩ := hwf cl hcl
    obtain ⟨l, hl, hfl⟩ := hf (clauseOf ν cl) (mem_formSet.2 ⟨cl, hcl, rfl⟩)
    refine ⟨(l.1.val, l.2), (mem_clauseOf ν cl l).1 hl, ?_⟩
    show (if h : l.1.val < ν then f ⟨l.1.val, h⟩ else false) = l.2
    rw [dif_pos l.1.2]
    exact hfl
  · rintro ⟨f, hf⟩
    refine ⟨fun i => f i.val, fun Cl hCl => ?_⟩
    obtain ⟨cl, hcl, rfl⟩ := mem_formSet.1 hCl
    obtain ⟨_, _, _, hlt⟩ := hwf cl hcl
    obtain ⟨l, hl, hfl⟩ := hf cl hcl
    exact ⟨(⟨l.1, hlt l hl⟩, l.2), (mem_clauseOf ν cl _).2 hl, hfl⟩

end Dom

/-! ## 2. Clause lists -/

section ClauseLists
variable {ν : ℕ} (C : ℕ) {cl : List Lit}

lemma prod_clauseOfG (hnd : (cl.map Prod.fst).Nodup) (hlt : ∀ l ∈ cl, l.1 < ν) :
    ∏ l ∈ clauseOf ν cl, pr C l.1.val = (cl.map fun l => pr C l.1).prod := by
  rw [← List.prod_toFinset _ (List.Nodup.of_map Prod.fst hnd), ← clauseOf_image hlt,
    Finset.prod_image (injC ν cl)]

lemma peLG_eq (hlt : ∀ l ∈ cl, l.1 < ν) :
    peL (NlimG C ν) C cl = cl.map fun l => (pr C l.1, if l.2 then 1 else 2) := by
  unfold peL
  apply List.map_congr_left
  intro l hl
  rw [primeAtIdx_prG C ν l.1 (hlt l hl)]

lemma psLG_eq (hlt : ∀ l ∈ cl, l.1 < ν) :
    psL (NlimG C ν) C cl = cl.map fun l => pr C l.1 := by
  unfold psL
  rw [peLG_eq C hlt, List.map_map]
  rfl

lemma qLG_eq (hlt : ∀ l ∈ cl, l.1 < ν) :
    qL (NlimG C ν) C cl = (cl.map fun l => pr C l.1).prod := by
  unfold qL; rw [psLG_eq C hlt]

lemma qLG_pos (hlt : ∀ l ∈ cl, l.1 < ν) : 0 < qL (NlimG C ν) C cl := by
  rw [qLG_eq C hlt]
  apply List.prod_pos
  intro a ha
  obtain ⟨l, _, rfl⟩ := List.mem_map.1 ha
  exact (pr_prime C l.1).pos

/-- A clause of at most three literals has modulus `≤ (pr C ν)^3`. -/
lemma qLG_le (hlt : ∀ l ∈ cl, l.1 < ν) (hlen : cl.length ≤ 3) :
    qL (NlimG C ν) C cl ≤ (pr C ν) ^ 3 := by
  rw [qLG_eq C hlt]
  have h1 : (cl.map fun l => pr C l.1).prod ≤ (pr C ν) ^ (cl.map fun l => pr C l.1).length :=
    List.prod_le_pow_card _ _ (by
      intro x hx
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
      exact pr_le_pr C (hlt l hl).le)
  refine h1.trans ?_
  rw [List.length_map]
  exact Nat.pow_le_pow_right (pr_prime C ν).pos hlen

/-- **The searched residue is `r mod q`** for any `r` with the right residues. -/
theorem rrLG_eq (Qm : ℕ) (hnd : (cl.map Prod.fst).Nodup) (hlt : ∀ l ∈ cl, l.1 < ν)
    (hq : qL (NlimG C ν) C cl ≤ Qm) (r : ℕ)
    (hr : ∀ l ∈ cl, r % pr C l.1 = if l.2 then 1 else 2) :
    rrL (NlimG C ν) C Qm cl = r % qL (NlimG C ν) C cl := by
  have hqL := qLG_eq C hlt
  have hq0 := qLG_pos C hlt
  unfold rrL
  rw [peLG_eq C hlt]
  refine selMin_eq List.nodup_range (List.mem_range.2 ((Nat.mod_lt _ hq0).trans_le hq)) ?_ ?_
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨Nat.mod_lt _ hq0, ?_⟩
    rw [List.all_eq_true]
    intro t ht
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ht
    simp only [decide_eq_true_eq]
    have hdvd : pr C l.1 ∣ qL (NlimG C ν) C cl := by
      rw [hqL]; exact List.dvd_prod (List.mem_map.2 ⟨l, hl, rfl⟩)
    rw [Nat.mod_mod_of_dvd _ hdvd]
    exact hr l hl
  · intro d hd hPd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hPd
    obtain ⟨hdq, hall⟩ := hPd
    rw [List.all_eq_true] at hall
    have hmod : d ≡ r [MOD (cl.map fun l => pr C l.1).prod] := by
      refine (Nat.modEq_list_map_prod_iff (s := fun l : Lit => pr C l.1) (coprime_pairwise hnd)).2 ?_
      intro l hl
      have h1 := hall (pr C l.1, if l.2 then 1 else 2) (List.mem_map.2 ⟨l, hl, rfl⟩)
      simp only [decide_eq_true_eq] at h1
      show d % pr C l.1 = r % pr C l.1
      rw [h1, hr l hl]
    have h2 : d % qL (NlimG C ν) C cl = r % qL (NlimG C ν) C cl := by rw [hqL]; exact hmod
    rw [← h2, Nat.mod_eq_of_lt hdq]

end ClauseLists

/-! ## 3. The formula data -/

/-- The formula data of a list formula. -/
noncomputable abbrev DofG (ν C : ℕ) (hC : 1 ≤ C) (φ : Form) (hwf : WFg ν φ) : CNFData ν :=
  cnfD ν C hC (formSet ν φ) (wfg_hne hwf) (wfg_hdist hwf)

section FormulaData
variable {ν : ℕ} (C : ℕ) (hC : 1 ≤ C) {φ : Form} (hwf : WFg ν φ)
include hwf

lemma qCG_eq {cl : List Lit} (hcl : cl ∈ φ) :
    (DofG ν C hC φ hwf).qC (clauseOf ν cl) = qL (NlimG C ν) C cl := by
  obtain ⟨_, _, hnd, hlt⟩ := hwf cl hcl
  rw [qLG_eq C hlt]
  exact prod_clauseOfG C hnd hlt

lemma rCG_mod {cl : List Lit} (hcl : cl ∈ φ) :
    ∀ l ∈ cl, (DofG ν C hC φ hwf).rC (clauseOf ν cl) % pr C l.1 = if l.2 then 1 else 2 := by
  obtain ⟨_, _, hnd, hlt⟩ := hwf cl hcl
  intro l hl
  set D := DofG ν C hC φ hwf with hD
  let i : Fin ν := ⟨l.1, hlt l hl⟩
  have hspec := D.rC_spec (clauseOf ν cl) i
  have hπ : D.π i = pr C l.1 := rfl
  have hlt3 := CNFData.eC_lt (clauseOf ν cl) i
  have hge := D.hge3 i
  have heC : CNFData.eC (clauseOf ν cl) i = if l.2 then 1 else 2 := by
    unfold CNFData.eC
    by_cases hb : l.2 = true
    · have : (i, false) ∉ clauseOf ν cl := by
        intro hmem
        have h1 := (mem_clauseOf ν cl _).1 hmem
        have := lit_eq hnd h1 hl (by simp [i])
        have h2 := congrArg Prod.snd this
        simp [hb] at h2
      simp [this, hb]
    · have hb' : l.2 = false := by simpa using hb
      have : (i, false) ∈ clauseOf ν cl := by
        rw [mem_clauseOf]
        have : (l.1, false) = l := by ext <;> simp [hb']
        simpa [i, this] using hl
      simp [this, hb']
  unfold Nat.ModEq at hspec
  rw [hπ] at hspec
  rw [hspec, heC]
  have : (if l.2 then 1 else 2 : ℕ) < pr C l.1 := by
    rw [← heC]; omega
  exact Nat.mod_eq_of_lt this

/-- `c_{r,q}` of a clause, read off the list-level data. -/
lemma c0LG_eq {cl : List Lit} (hcl : cl ∈ φ) (Qm Rh h : ℕ) (hh : h.Prime)
    (hcop : ∀ i, i < ν → Nat.Coprime h (pr C i))
    (hq : qL (NlimG C ν) C cl ≤ Qm) (hR : h * Qm ≤ Rh) :
    c0L (NlimG C ν) C Qm Rh h cl =
      cfun h ((DofG ν C hC φ hwf).rC (clauseOf ν cl) : ℤ) (qL (NlimG C ν) C cl) := by
  obtain ⟨hne, hlen, hnd, hlt⟩ := hwf cl hcl
  have hCl : clauseOf ν cl ∈ (DofG ν C hC φ hwf).Φ := mem_formSet.2 ⟨cl, hcl, rfl⟩
  have hqpos := qLG_pos C hlt
  have hrr := rrLG_eq C Qm hnd hlt hq _ (rCG_mod C hC hwf hcl)
  have hcopq : Nat.Coprime h (qL (NlimG C ν) C cl) := by
    rw [qLG_eq C hlt]
    refine Nat.coprime_list_prod_right_iff.2 (fun n hn => ?_)
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hn
    exact hcop l.1 (hlt l hl)
  have hrcop : Nat.Coprime ((DofG ν C hC φ hwf).rC (clauseOf ν cl)) (qL (NlimG C ν) C cl) := by
    rw [← qCG_eq C hC hwf hcl]
    exact (DofG ν C hC φ hwf).rC_coprime _ hCl
  unfold c0L
  exact cfunC_eq Rh h _ _ (qL (NlimG C ν) C cl) (le_trans (Nat.mul_le_mul_left h hq) hR)
    hh.one_lt hqpos hcopq hrcop (by rw [hrr, Nat.mod_mod])

lemma yClG_eq {cl : List Lit} (hcl : cl ∈ φ) (Qm Rh h : ℕ) (hh : h.Prime)
    (hcop : ∀ i, i < ν → Nat.Coprime h (pr C i))
    (hq : qL (NlimG C ν) C cl ≤ Qm) (hR : h * Qm ≤ Rh) :
    yClG (NlimG C ν) C Qm Rh h cl =
      (cfun h ((DofG ν C hC φ hwf).rC (clauseOf ν cl) : ℤ) ((DofG ν C hC φ hwf).qC (clauseOf ν cl)),
        (DofG ν C hC φ hwf).qC (clauseOf ν cl), 1) := by
  unfold yClG
  rw [qCG_eq C hC hwf hcl, c0LG_eq C hC hwf hcl Qm Rh h hh hcop hq hR]

end FormulaData

lemma cfunC_unaryG (C ν Qm Rh h : ℕ) (hh : h.Prime) (hcop : ∀ i, i < ν → Nat.Coprime h (pr C i))
    (hprQ : ∀ i, i < ν → pr C i ≤ Qm) (hR : h * Qm ≤ Rh) (v : ℕ) (hv : v < ν) (r : ℕ)
    (hr3 : 3 ≤ r) (hrp : r < pr C v) : cfunC Rh h r (pr C v) = cfun h (r : ℤ) (pr C v) := by
  have hrq : Nat.Coprime r (pr C v) := by
    have : Nat.Coprime (pr C v) r := (Nat.Prime.coprime_iff_not_dvd (pr_prime C v)).2
      (fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega))
    exact this.symm
  exact cfunC_eq Rh h r r (pr C v) (le_trans (Nat.mul_le_mul_left h (hprQ v hv)) hR)
    hh.one_lt (pr_prime C v).pos (hcop v hv) hrq rfl

/-! ## 4. The exclusion list is the exclusion set -/

section Ys
variable {ν : ℕ} (C : ℕ) (hC : 1 ≤ C) {φ : Form} (hwf : WFg ν φ)
include hwf

/-- **The exclusion list of the list-level map is the exclusion set** of the system
(`Yset D (fun _ => 1)`, with `c0 = cfun h r q`). -/
theorem YslG_mem (Qm Rh h : ℕ) (hh : h.Prime) (hcop : ∀ i, i < ν → Nat.Coprime h (pr C i))
    (hprQ : ∀ i, i < ν → pr C i ≤ Qm) (hqQ : ∀ cl ∈ φ, qL (NlimG C ν) C cl ≤ Qm)
    (hR : h * Qm ≤ Rh) (t : ℕ × ℕ × ℕ) :
    t ∈ YslG (NlimG C ν) C ν Qm Rh h φ ↔
      ∃ y ∈ Yset (DofG ν C hC φ hwf) (fun _ : Clause ν => 1),
        t = (cfun h y.1 y.2.1, y.2.1, y.2.2) := by
  unfold YslG
  rw [List.mem_append, mem_yUnG_iff, List.mem_map]
  constructor
  · rintro (⟨v, hv, r, hr3, hrp, rfl⟩ | ⟨cl, hcl, rfl⟩)
    · refine ⟨((r : ℤ), pr C v, 1), ?_, ?_⟩
      · rw [mem_Yset_iff]
        exact Or.inl ⟨⟨v, hv⟩, r, hr3, hrp, rfl⟩
      · dsimp only
        rw [cfunC_unaryG C ν Qm Rh h hh hcop hprQ hR v hv r hr3 hrp]
    · refine ⟨(((DofG ν C hC φ hwf).rC (clauseOf ν cl) : ℤ),
        (DofG ν C hC φ hwf).qC (clauseOf ν cl), 1), ?_, ?_⟩
      · rw [mem_Yset_iff]
        exact Or.inr ⟨clauseOf ν cl, mem_formSet.2 ⟨cl, hcl, rfl⟩, rfl⟩
      · exact yClG_eq C hC hwf hcl Qm Rh h hh hcop (hqQ cl hcl) hR
  · rintro ⟨y, hy, rfl⟩
    rw [mem_Yset_iff] at hy
    rcases hy with ⟨i, r, hr3, hrp, rfl⟩ | ⟨Cl, hCl, rfl⟩
    · left
      refine ⟨i.val, i.2, r, hr3, hrp, ?_⟩
      dsimp only
      rw [cfunC_unaryG C ν Qm Rh h hh hcop hprQ hR i.val i.2 r hr3 hrp]
      rfl
    · right
      obtain ⟨cl, hcl, rfl⟩ := mem_formSet.1 hCl
      exact ⟨cl, hcl, yClG_eq C hC hwf hcl Qm Rh h hh hcop (hqQ cl hcl) hR⟩

end Ys

/-! ## 5. The speed list is the speed set -/

/-- **The list `Inp.famV x` is the speed set of the plain system of the formula.**  `x` is an input
whose fields are the parameters of `mkPlain ν C T ..`. -/
theorem famV_genG (C T : ℕ) (hC : 1 ≤ C) {ν : ℕ} {φ : Form} (hwf : WFg ν φ) (x : Inp)
    (hxC : Inp.C x = C) (hxM : Inp.M x = Mpl C (pr C ν) T)
    (hxh : Inp.h x = hp C (Mpl C (pr C ν) T)) (hxB : Inp.B x = Bp C)
    (hPn : (Inp.Ps x).Nodup)
    (hPs : (Inp.Ps x).toFinset = (DofG ν C hC φ hwf).Z)
    (hYs : ∀ t, t ∈ Inp.Ys x ↔ ∃ y ∈ Yset (DofG ν C hC φ hwf) (fun _ : Clause ν => 1),
      t = (cfun (hp C (Mpl C (pr C ν) T)) y.1 y.2.1, y.2.1, y.2.2)) (v : ℕ) :
    v ∈ Inp.famV x ↔
      v ∈ (mkPlain ν C T hC (formSet ν φ) (wfg_hne hwf) (wfg_hdist hwf) (wfg_hcl hwf)).toGP.V :=
  famV_eq (mkPlain ν C T hC (formSet ν φ) (wfg_hne hwf) (wfg_hdist hwf) (wfg_hcl hwf)).toGP
    rfl rfl rfl rfl x hxC hxM hxh hxB hPn hPs hYs v

/-- The list of primes is the set of the variable primes. -/
lemma varPrimesG_toFinset (C ν : ℕ) (hC : 1 ≤ C) {φ : Form} (hwf : WFg ν φ) :
    (varPrimesG (NlimG C ν) C ν).toFinset = (DofG ν C hC φ hwf).Z := by
  ext p
  rw [List.mem_toFinset]
  show p ∈ varPrimesG (NlimG C ν) C ν ↔ p ∈ Finset.univ.image (DofG ν C hC φ hwf).π
  rw [mem_varPrimesG (NlimG C ν) C ν (nth_le_NlimG C ν) p, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  · rintro ⟨i, _, rfl⟩
    exact ⟨i.val, i.2, rfl⟩

end GapHardness

#print axioms GapHardness.rrLG_eq
#print axioms GapHardness.c0LG_eq
#print axioms GapHardness.YslG_mem
#print axioms GapHardness.famV_genG

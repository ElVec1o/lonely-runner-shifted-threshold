/-
# Theorem G1 with a polynomial-time map (P1, part 5).   STATUS: written, NOT compiled.

Combines `PTimeCx` (`gapMap C a0 : GIn → List ℕ` is `PTime`) with the semantic G1 (`G1Plain`, `Pad`,
`PTimePad`) and the bridge `PTimeData` (list data = formula data).

* `plain_card_le`      `|V| + 1 ≤ a M` for the plain system with any `T ≥ ν + 2C(ν p_ν + m) + 1`
                        (the arithmetic of `G1_plain_sz`, with the gadget bound as a hypothesis).
* `gapMap_spec`        for `ν = |u|`, `φ` with `WFg ν φ`:  `gapMap C a0 (u, φ)` is duplicate-free,
                        and `SatL φ` gives `GapYes`, `¬ SatL φ` gives `GapNo` (factor `C`).
* `G1_PT`              the complexity-level statement (`GapRedPT`):
                        for `C ≥ 1`, `a ≥ aLean C + 1` there is a `PTime` map `f` on padded list formulas
                        with these properties.  For every integer `C ≥ 2` see `G1_PT_exists`.
-/
import Mathlib
import LRSpectrumFull.CxGap5d
import LRSpectrumFull.GapHardness.Defs
import LRSpectrumFull.GapHardness.Pad
import LRSpectrumFull.GapHardness.G1Plain
import LRSpectrumFull.GapHardness.PTimePad
import LRSpectrumFull.GapHardness.PTimeDefs
import LRSpectrumFull.GapHardness.PTimeData
import LRSpectrumFull.GapHardness.PTimeCx

namespace GapHardness

open LonelyCx LonelyCxGap LonelyNP LonelyNPGap LonelyNPRegime LonelyNPGap2

/-! ## 1. The count -/

lemma plain_card_le (C : ℕ) (hC : 1 ≤ C) (a : ℕ) (ha : aLean C + 1 ≤ a) (ν : ℕ)
    (Φ : Finset (Clause ν)) (hne : ∀ Cl ∈ Φ, Cl.Nonempty)
    (hdist : ∀ Cl ∈ Φ, ∀ l ∈ Cl, ∀ l' ∈ Cl, l.1 = l'.1 → l = l')
    (hcl : ∀ Cl ∈ Φ, Cl.card ≤ 3) (T : ℕ)
    (hT : ν + 2 * C * (ν * pr C ν + Φ.card) + 1 ≤ T) :
    (mkPlain ν C T hC Φ hne hdist hcl).toGP.V.card + 1 ≤
      a * (mkPlain ν C T hC Φ hne hdist hcl).M := by
  set A := mkPlain ν C T hC Φ hne hdist hcl with hA
  have hPm : ∀ i : Fin ν, (cnfD ν C hC Φ hne hdist).π i ≤ pr C ν :=
    fun i => pr_le_pr C (le_of_lt i.2)
  have hcard := A.card_toGP_le (pr C ν) hPm
  have hMge : T ≤ A.M := le_trans (le_max_right _ _) (Mpl_ge C (pr C ν) T)
  have hM1 : 1 ≤ A.M := by have := A.hM8; omega
  have hhle : A.h ≤ 2 * (4 * C * (2 * C + 1) * A.M) := hp_le C A.M hC hM1
  have hX1 : 1 ≤ 4 * C * (2 * C + 1) * A.M :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hG : (ν + 2 * C * (ν * pr C ν + Φ.card)) + 1 ≤ A.M := le_trans hT hMge
  exact count_arith (Nat.clog 3 (Bp C) + 1) C A.M (4 * C * (2 * C + 1) * A.M) A.h
    (ν + 2 * C * (ν * pr C ν + Φ.card)) a _ rfl hhle hX1 hG
    (by unfold aLean at ha; omega) hcard

/-! ## 2. Correctness of the list map -/

set_option maxHeartbeats 1600000 in
theorem gapMap_spec (C a0 : ℕ) (hC : 1 ≤ C) (ha : aLean C + 1 ≤ a0) (u : List Unit) (φ : Form)
    (hwf : WFg u.length φ) :
    (gapMap C a0 (u, φ)).Nodup ∧
    (SatL φ → GapYes (gapMap C a0 (u, φ)).toFinset a0) ∧
    (¬ SatL φ → GapNo (gapMap C a0 (u, φ)).toFinset a0 C) := by
  classical
  have ha1 : 1 ≤ a0 := by unfold aLean at ha; omega
  set x : GIn := (u, φ) with hx
  have hν : gnu x = u.length := rfl
  have hmφ : gm x = φ.length := rfl
  set T : ℕ := gT C x with hT
  set A := mkPlain u.length C T hC (formSet u.length φ) (wfg_hne hwf) (wfg_hdist hwf)
    (wfg_hcl hwf) with hA
  set S := A.toGP with hS
  -- the parameters of the list map are those of `A`
  have hMA : gM C x = A.M := gM_eq C x
  have hH' : gH C x = hp C (Mpl C (pr C u.length) T) := gH_eq C hC x
  have hHA : gH C x = A.h := hH'
  have hh : (gH C x).Prime := by rw [hHA]; exact A.hh
  have hcop : ∀ i, i < u.length → Nat.Coprime (gH C x) (pr C i) := by
    intro i hi
    have h1 : pr C i + 1 ≤ A.M := (A.hπ ⟨i, hi⟩).2
    have h2 : 4 * C * (2 * C + 1) * A.M ≤ A.h := A.hhb
    have h3 : A.M ≤ 4 * C * (2 * C + 1) * A.M :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    rw [hHA]
    exact (Nat.coprime_primes A.hh (pr_prime C i)).2 (by omega)
  have hprQ : ∀ i, i < u.length → pr C i ≤ gM C x := by
    intro i hi
    have h1 : pr C i + 1 ≤ A.M := (A.hπ ⟨i, hi⟩).2
    rw [hMA]; omega
  have hqQ : ∀ cl ∈ φ, qL (NlimG C u.length) C cl ≤ gM C x := by
    intro cl hcl
    obtain ⟨_, hlen, _, hlt⟩ := hwf cl hcl
    have h1 := qLG_le C hlt hlen
    have h2 : pr C u.length ^ 3 + 1 ≤ A.M :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (Mpl_ge C (pr C u.length) T)
    rw [hMA]; omega
  have hR : gH C x * gM C x ≤ gRh C x := le_rfl
  -- the input of `famV` encodes `A`
  have hxC : Inp.C (gInp C x) = C := length_unaryL C
  have hxM : Inp.M (gInp C x) = Mpl C (pr C u.length) T := (length_unaryL _).trans hMA
  have hxh : Inp.h (gInp C x) = hp C (Mpl C (pr C u.length) T) := (length_unaryL _).trans hH'
  have hxB : Inp.B (gInp C x) = Bp C := Bc_eq C
  have hPn : (Inp.Ps (gInp C x)).Nodup := varPrimesG_nodup _ _ _
  have hPs : (Inp.Ps (gInp C x)).toFinset = (DofG u.length C hC φ hwf).Z :=
    varPrimesG_toFinset C u.length hC hwf
  have hYs : ∀ t, t ∈ Inp.Ys (gInp C x) ↔
      ∃ y ∈ Yset (DofG u.length C hC φ hwf) (fun _ : Clause u.length => 1),
        t = (cfun (hp C (Mpl C (pr C u.length) T)) y.1 y.2.1, y.2.1, y.2.2) := by
    intro t
    have e := YslG_mem C hC hwf (gM C x) (gRh C x) (gH C x) hh hcop hprQ hqQ hR t
    have h2 : Inp.Ys (gInp C x) =
        YslG (NlimG C u.length) C u.length (gM C x) (gRh C x) (gH C x) φ := rfl
    rw [h2, e, hH']
  have hfam := famV_genG C T hC hwf (gInp C x) hxC hxM hxh hxB hPn hPs hYs
  have hV0mem : ∀ v, v ∈ gV0 C x ↔ v ∈ S.V := fun v => by
    unfold gV0
    rw [dedupL_mem]
    exact hfam v
  have hV0fin : (gV0 C x).toFinset = S.V := by
    ext v
    rw [List.mem_toFinset]
    exact hV0mem v
  have hV0nd : (gV0 C x).Nodup := dedupL_nodup _
  have hlen : (gV0 C x).length = S.V.card := by
    rw [← hV0fin]
    exact (List.toFinset_card_of_nodup hV0nd).symm
  -- the count
  have hTdef : T = u.length + 2 * C * (u.length * pr C u.length + φ.length) + 1 := by
    rw [hT]
    unfold gT
    rw [gP_eq] <;> rfl
  have hnum : S.V.card + 1 ≤ a0 * S.M := by
    refine plain_card_le C hC a0 ha u.length (formSet u.length φ) (wfg_hne hwf) (wfg_hdist hwf)
      (wfg_hcl hwf) T ?_
    have hc := wfg_card u.length φ
    have h2 : u.length * pr C u.length + (formSet u.length φ).card ≤
        u.length * pr C u.length + φ.length := by omega
    have h3 := Nat.mul_le_mul_left (2 * C) h2
    omega
  have hB : ∀ v ∈ S.V, v ≤ (gV0 C x).sum := fun v hv => mem_le_sum _ v ((hV0mem v).2 hv)
  -- `L` and `M` of the list input
  have hPs' : (Inp.Ps (gInp C x)).toFinset = S.P := hPs
  have hPrL : Inp.Pr (gInp C x) = S.Pr := by
    unfold Inp.Pr GSys.Pr
    rw [← hPs', List.prod_toFinset _ hPn]
    simp
  have hxhS : Inp.h (gInp C x) = S.h := hxh
  have hL : Inp.L (gInp C x) = S.L := by
    unfold Inp.L GSys.L
    rw [hxhS, hPrL]
  have hMS : gM C x = S.M := hMA
  have hpad : gPad C a0 x =
      (List.range (a0 * S.M - 1 - S.V.card)).map (padSpeed S (gV0 C x).sum) := by
    unfold gPad
    rw [hMS, hlen]
    apply List.map_congr_left
    intro i _
    unfold padSpeed
    rw [hL]
  have hfin : (gapMap C a0 x).toFinset =
      S.V ∪ padSet S (gV0 C x).sum (a0 * S.M - 1 - S.V.card) := by
    unfold gapMap
    rw [hpad, List.toFinset_append, hV0fin]
    congr 1
  have hnd : (gapMap C a0 x).Nodup := by
    unfold gapMap
    rw [hpad]
    refine List.pairwise_append.2 ⟨hV0nd, (List.nodup_range).map (padSpeed_inj S _), ?_⟩
    intro a ha' b hb hab
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    refine Finset.disjoint_left.1
      (padSet_disjoint S (gV0 C x).sum (a0 * S.M - 1 - S.V.card) hB) ((hV0mem a).1 ha') ?_
    rw [hab]
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (List.mem_range.1 hi), rfl⟩
  obtain ⟨_, hyes, hno⟩ := pad_gap_exp S a0 ha1 hnum (gV0 C x).sum hB
  refine ⟨hnd, fun hsat => ?_, fun hns => ?_⟩
  · rw [hfin]
    apply hyes
    obtain ⟨z, hz⟩ := (DofG u.length C hC φ hwf).sat_iff_solves.1 ((satLG_iff hwf).2 hsat)
    exact ⟨z, (A.toGP_solves z).2 hz, A.toGP.adm_of_plain A.toGP_plain z ((A.toGP_solves z).2 hz)⟩
  · rw [hfin]
    apply hno
    rintro ⟨z, hz⟩
    exact hns ((satLG_iff hwf).1 ((DofG u.length C hC φ hwf).sat_iff_solves.2
      ⟨z, (A.toGP_solves z).1 hz⟩))

/-! ## 3. Theorem G1 with a polynomial-time map -/

/-- **Theorem G1, complexity form** (`GapRedPT`).  For every `C ≥ 1` and every `a ≥ aLean C + 1` there is a
`PTime` map `f` from padded list formulas `(u, φ)` (`ν = |u|` unary, clauses non-empty, at most three
literals on distinct variables `< ν`) to duplicate-free lists of integers (speeds) such that a
satisfiable formula gives `ML = a/(n+1)` and an unsatisfiable one `ML < a/(C (n+1))`. -/
theorem G1_PT (C : ℕ) (hC : 1 ≤ C) (a : ℕ) (ha : aLean C + 1 ≤ a) :
    ∃ f : List Unit × Form → List ℕ, PTime f ∧ ∀ x : List Unit × Form, WFg x.1.length x.2 →
      (f x).Nodup ∧ (SatL x.2 → GapYes (f x).toFinset a) ∧
        (¬ SatL x.2 → GapNo (f x).toFinset a C) :=
  ⟨gapMap C a, ptime_gapMap C a hC, fun x hwf => gapMap_spec C a hC ha x.1 x.2 hwf⟩

/-- Every integer `C ≥ 2`: some `a_C` works for all larger `a`. -/
theorem G1_PT_exists (C : ℕ) (hC : 2 ≤ C) :
    ∃ aC : ℕ, ∀ a : ℕ, aC < a →
      ∃ f : List Unit × Form → List ℕ, PTime f ∧ ∀ x : List Unit × Form, WFg x.1.length x.2 →
        (f x).Nodup ∧ (SatL x.2 → GapYes (f x).toFinset a) ∧
          (¬ SatL x.2 → GapNo (f x).toFinset a C) :=
  ⟨aLean C, fun a ha => G1_PT C (by omega) a ha⟩

/-- The output size is polynomial in the input size (`PTime.psize_le`). -/
theorem gapMap_psize (C a0 : ℕ) (hC : 1 ≤ C) :
    ∃ c : ℕ, ∀ x : List Unit × Form, psize (gapMap C a0 x) ≤ (psize x + c) ^ c :=
  (ptime_gapMap C a0 hC).psize_le

end GapHardness

#print axioms GapHardness.plain_card_le
#print axioms GapHardness.gapMap_spec
#print axioms GapHardness.G1_PT
#print axioms GapHardness.G1_PT_exists

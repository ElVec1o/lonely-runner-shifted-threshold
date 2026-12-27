/-
# Theorem G1 (constant-factor gap at thresholds of order 1/n), plain systems.   STATUS: written, NOT compiled.

Paper A, `thm:const` read at the scale `kappa = n ML` (OPUS_GAP1 §2.1, TESTS_GAP1 S2).  For every integer
`C ≥ 1` there is a constant `aLean C` such that for every integer `a ≥ aLean C + 1` and every 3-CNF
formula `Φ` there is a finite set `V` of positive integers with `n = |V|`:

* `Φ` satisfiable    ⇒ `ML(V) = a/(n+1)`          (`GapYes V a`);
* `Φ` unsatisfiable  ⇒ `ML(V) < a/(C (n+1))`      (`GapNo V a C`),

and `n + 1 = a M` with `M ≤ 2 max(8C, p_ν^3 + 1, T)`, `p_ν` the `(2C+ν)`-th prime, `T` the gadget count
(so `n` is polynomial in the size of `Φ` for fixed `C`, `a`).  This is the EXISTENCE form (`GapRedSem`; no hardness content);
that the map `Φ ↦ V` is computable in polynomial time is NOT proved (`MISSING.md`, P1).

Constants.  `aLean C = 2 C (⌈log_3 B'⌉ + 1) + 4 C (2C + 1)`, `B' = lcm(1..2C-1)`.  Paper A's `a_C = 2 C (k+1)
+ 2 C (2C+1)` (`a_2 = 32`) uses a prime `h ∈ [4C(2C+1)M, (1+o(1)) 4C(2C+1)M]`; Mathlib has Bertrand's
postulate but no prime-gap result of that strength, so the Lean statement uses `h ≤ 2 · 4C(2C+1)M`, which
doubles the reference-family term `4C(2C+1)`.  `aLean 2 = 52` (paper: 32; with Lemma B paper: 28).

Contents.
* `two_pow_clog_le`, `Mpl`, `Mpl_ge`, `Mpl_le`, `Mpl_prime_dvd`  : `M = 2^⌈log_2 max(8C, p_ν^3+1, T)⌉`.
* `PlainParams D`, `mkPlain`               : the parameters (plain `C`-system: offsets `1`, moduli `≤ M - 1`).
* `PlainParams.toGP`                        : the `GSys` of the formula (clock depth `⌈log_3 B'⌉`, `g = 3`,
                                              `N = 2 C M`).  `toGP_solves`, `toGP_plain`.
* `PlainParams.card_toGP_le`                : `|V| ≤ (k+1) 2CM + (h-1)/2 + ν + 2C(ν p_ν + m)`.
* `count_arith`                             : the arithmetic of `|V| + 1 ≤ a M`.
* `G1_plain_sz`, `G1_plain`                 : the theorem.
-/
import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.LonelyNPSharp
import LRSpectrumFull.LonelyNPRegime
import LRSpectrumFull.LonelyNPGap
import LRSpectrumFull.LonelyNPGap2
import LRSpectrumFull.CxGap
import LRSpectrumFull.GapHardness.Defs
import LRSpectrumFull.GapHardness.Pad

open Finset LonelyNP LonelyNPSharp LonelyNPRegime LonelyNPGap LonelyNPGap2 LonelyCxGap

namespace GapHardness

/-! ## 1. The modulus `M` and the constant -/

lemma two_pow_clog_le (y : ℕ) (hy : 1 < y) : 2 ^ Nat.clog 2 y ≤ 2 * y := by
  have h1 : 2 ^ (Nat.clog 2 y - 1) < y := by
    simpa [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hy
  have hpos : 0 < Nat.clog 2 y := Nat.clog_pos (by norm_num) hy
  have : 2 ^ Nat.clog 2 y = 2 * 2 ^ (Nat.clog 2 y - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

/-- `M`: the least power of `2` that is `≥ max (8 C) (p^3 + 1) T`. -/
noncomputable def Mpl (C pm T : ℕ) : ℕ := 2 ^ Nat.clog 2 (max (max (8 * C) (pm ^ 3 + 1)) T)

lemma Mpl_ge (C pm T : ℕ) : max (max (8 * C) (pm ^ 3 + 1)) T ≤ Mpl C pm T :=
  Nat.le_pow_clog (by norm_num) _

lemma Mpl_prime_dvd (C pm T p : ℕ) (hp : p.Prime) (h : p ∣ Mpl C pm T) : p = 2 := by
  unfold Mpl at h
  have := hp.dvd_of_dvd_pow h
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this

lemma Mpl_le (C pm T : ℕ) (hC : 1 ≤ C) :
    Mpl C pm T ≤ 2 * max (max (8 * C) (pm ^ 3 + 1)) T := by
  have hy : 1 < max (max (8 * C) (pm ^ 3 + 1)) T :=
    lt_of_lt_of_le (show 1 < 8 * C by omega) (le_trans (le_max_left _ _) (le_max_left _ _))
  exact two_pow_clog_le _ hy

/-- The constant of the Lean statement (Bertrand in place of a prime-gap theorem). -/
def aLean (C : ℕ) : ℕ := 2 * C * (Nat.clog 3 (Bp C) + 1) + 4 * C * (2 * C + 1)

/-- The arithmetic of `|V| + 1 ≤ a M`. -/
lemma count_arith (K C M X h G a Vc : ℕ) (hX : X = 4 * C * (2 * C + 1) * M) (hh : h ≤ 2 * X)
    (hX1 : 1 ≤ X) (hG : G + 1 ≤ M) (ha : 2 * C * K + 4 * C * (2 * C + 1) + 1 ≤ a)
    (hV : Vc ≤ K * (2 * C * M) + (h - 1) / 2 + G) : Vc + 1 ≤ a * M := by
  have h1 : (2 * C * K + 4 * C * (2 * C + 1) + 1) * M ≤ a * M := Nat.mul_le_mul_right M ha
  have e : (2 * C * K + 4 * C * (2 * C + 1) + 1) * M = K * (2 * C * M) + X + M := by
    rw [hX]; ring
  omega

/-! ## 2. Plain parameters and the system of a formula -/

section Plain

variable {ν : ℕ}

/-- Parameters of the plain gap construction: `C ≥ 1`, `M ≥ 8C`, `h` prime `≥ 4C(2C+1)M`, variable
primes `> 2C` with `π_i + 1 ≤ M`, `π_i ∤ M`, `3 ∤ M`, and every clause modulus `≤ M - 1`. -/
structure PlainParams (D : CNFData ν) where
  C : ℕ
  M : ℕ
  h : ℕ
  hC : 1 ≤ C
  hM8 : 8 * C ≤ M
  hh : h.Prime
  hhb : 4 * C * (2 * C + 1) * M ≤ h
  hπ : ∀ i, 2 * C < D.π i ∧ D.π i + 1 ≤ M
  hπM : ∀ i, ¬ D.π i ∣ M
  h3M : ¬ 3 ∣ M
  hq : ∀ Cl ∈ D.Φ, D.qC Cl + 1 ≤ M

namespace PlainParams

variable {D : CNFData ν} (A : PlainParams D)

lemma h_gt : 2 * A.C * A.M < A.h := by
  have h1 := A.hhb
  have h2 := A.hC
  have h3 := A.hM8
  have h4 : 0 < A.C * A.M := Nat.mul_pos (by omega) (by omega)
  have h5 : 0 ≤ A.C * A.C * A.M := Nat.zero_le _
  nlinarith

lemma two_C_le_h : 2 * A.C ≤ A.h := by
  have := A.h_gt
  have := A.hM8
  have := A.hC
  have h1 : 2 * A.C ≤ 2 * A.C * A.M := Nat.le_mul_of_pos_right _ (by omega)
  omega

lemma Y_spec : ∀ y ∈ Yset D (fun _ : Clause ν => 1),
    (∃ Q ⊆ D.Z, y.2.1 = ∏ p ∈ Q, p) ∧ 2 ≤ y.2.1 ∧ IsCoprime y.1 (y.2.1 : ℤ) ∧
      1 ≤ y.2.2 ∧ 2 * A.C * A.M * y.2.2 < A.h * y.2.1 := by
  classical
  intro y hy
  have hgt := A.h_gt
  rcases Finset.mem_union.1 hy with hy | hy
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hi
    rw [Finset.mem_Icc] at hr
    have hp3 := D.hge3 i
    refine ⟨⟨{D.π i}, ?_, by simp⟩, by simp; omega, ?_, by simp, ?_⟩
    · intro p hp
      rw [Finset.mem_singleton] at hp
      subst hp
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
    · simp only
      apply Nat.isCoprime_iff_coprime.2
      apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd (D.hprime i)]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    · simp only
      nlinarith
  · obtain ⟨Cl, hCl, rfl⟩ := Finset.mem_image.1 hy
    have h3 := D.qC_ge Cl hCl
    have hinj : Set.InjOn (fun l : Fin ν × Bool => D.π l.1) (Cl : Set (Fin ν × Bool)) := by
      intro l hl l' hl' he
      exact D.hdist Cl hCl l hl l' hl' (D.hinj he)
    refine ⟨⟨Cl.image (fun l => D.π l.1), ?_, ?_⟩, by simp only; omega,
      Nat.isCoprime_iff_coprime.2 (D.rC_coprime Cl hCl), by simp, ?_⟩
    · intro p hp
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hp
      exact Finset.mem_image.2 ⟨l.1, Finset.mem_univ _, rfl⟩
    · simp only
      unfold CNFData.qC
      rw [Finset.prod_image hinj]
    · simp only
      have h5 : A.h * 3 ≤ A.h * D.qC Cl := Nat.mul_le_mul_left _ h3
      nlinarith [h5, hgt]

/-- The `GSys` of the formula (plain: all offsets `1`). -/
noncomputable def toGP : GSys where
  C := A.C
  M := A.M
  h := A.h
  g := 3
  k := Nat.clog 3 (Bp A.C)
  N := 2 * A.C * A.M
  B := Bp A.C
  P := D.Z
  Z := D.Z
  Y := Yset D (fun _ : Clause ν => 1)
  hC := A.hC
  hM := by have := A.hC; have := A.hM8; omega
  hh := A.hh
  hhb := A.hhb
  hPp := fun p hp => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    exact D.hprime i
  hP2C := fun p hp => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    exact (A.hπ i).1
  hPM := fun p hp => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    have := (A.hπ i).2; omega
  hPd := fun p hp => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    exact A.hπM i
  hZP := subset_rfl
  hY := A.Y_spec
  hg := by norm_num
  hgM := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 A.h3M
  hN := le_rfl
  hchain := fun _ => by
    have h1 := A.hM8
    have h2 := A.hC
    have h3 : (2 * A.C - 1) ^ 2 ≤ (2 * A.C) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h4 : A.C * (8 * A.C) ≤ A.C * A.M := Nat.mul_le_mul_left _ h1
    nlinarith
  hBd := fun b h1 h2 => Bp_dvd _ b h1 h2
  hBc := Bp_coprime_hP A.C A.h A.hh A.two_C_le_h D.Z (fun p hp => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨D.hprime i, (A.hπ i).1⟩)
  hNB := Nat.mul_le_mul_left _ (Nat.le_pow_clog (by norm_num) _)

lemma toGP_solves (x : ℤ) : A.toGP.Solves x ↔ D.SolvesZX x := by
  unfold GSys.Solves CNFData.SolvesZX
  show (∀ p ∈ D.Z, ¬ (p : ℤ) ∣ x) ∧ (∀ y ∈ Yset D (fun _ : Clause ν => 1), ¬ x ≡ y.1 [ZMOD y.2.1]) ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun rq hrq => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (LonelyNPGap2.CNFParams.mem_X (D := D) (fun _ : Clause ν => 1) rq).1 hrq
    exact h2 y hy
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y hy => ?_⟩
    exact h2 (y.1, y.2.1) ((LonelyNPGap2.CNFParams.mem_X (D := D) (fun _ : Clause ν => 1) _).2
      ⟨y, hy, rfl⟩)

lemma toGP_plain : A.toGP.Plain := by
  classical
  unfold GSys.Plain
  intro y hy
  rcases Finset.mem_union.1 hy with hy | hy
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hi
    exact ⟨rfl, (A.hπ i).2⟩
  · obtain ⟨Cl, hCl, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨rfl, A.hq Cl hCl⟩

/-- `|V| ≤ (k+1) 2CM + (h-1)/2 + (ν + 2C(ν P + m))`. -/
lemma card_toGP_le (Pm : ℕ) (hP : ∀ i, D.π i ≤ Pm) :
    A.toGP.V.card ≤ (Nat.clog 3 (Bp A.C) + 1) * (2 * A.C * A.M) + (A.h - 1) / 2 +
      (ν + 2 * A.C * (ν * Pm + D.Φ.card)) := by
  have h := LonelyCxGap.card_V_le A.toGP
  have hZ := LonelyNPGap2.CNFParams.card_Z_le (D := D)
  have hY := Nat.mul_le_mul_left (2 * A.C)
    (LonelyNPGap2.CNFParams.card_Yset_le (D := D) (fun _ : Clause ν => 1) Pm hP)
  have e1 : A.toGP.k = Nat.clog 3 (Bp A.C) := rfl
  have e2 : A.toGP.N = 2 * A.C * A.M := rfl
  have e3 : A.toGP.h = A.h := rfl
  have e4 : A.toGP.C = A.C := rfl
  have e5 : A.toGP.Z = D.Z := rfl
  have e6 : A.toGP.Y = Yset D (fun _ : Clause ν => 1) := rfl
  rw [e1, e2, e3, e4, e5, e6] at h
  omega

/-- **Gap with padding for the plain system.** -/
theorem plain_pad (a : ℕ) (ha : 1 ≤ a) (hcard : A.toGP.V.card + 1 ≤ a * A.M) :
    ∃ V : Finset ℕ, V.card + 1 = a * A.M ∧ (Sat D.Φ → GapYes V a) ∧ (¬ Sat D.Φ → GapNo V a A.C) := by
  obtain ⟨V, _, hc, hy, hn⟩ := pad_gap A.toGP a ha hcard
  refine ⟨V, hc, fun hsat => hy ?_, fun hns => hn ?_⟩
  · obtain ⟨x, hx⟩ := D.sat_iff_solves.1 hsat
    have hs := (A.toGP_solves x).2 hx
    exact ⟨x, hs, A.toGP.adm_of_plain A.toGP_plain x hs⟩
  · rintro ⟨x, hx⟩
    exact hns (D.sat_iff_solves.2 ⟨x, (A.toGP_solves x).1 hx⟩)

end PlainParams

end Plain

/-! ## 3. The parameters for a formula -/

lemma qC_le_pow (ν C : ℕ) (D : CNFData ν) (Pm : ℕ) (hPm : 1 ≤ Pm) (hP : ∀ i, D.π i ≤ Pm)
    (Cl : Clause ν) (hcl : Cl.card ≤ 3) : D.qC Cl ≤ Pm ^ 3 := by
  unfold CNFData.qC
  calc ∏ l ∈ Cl, D.π l.1 ≤ Pm ^ Cl.card :=
        Finset.prod_le_pow_card _ _ _ (fun l _ => hP l.1)
    _ ≤ Pm ^ 3 := Nat.pow_le_pow_right hPm hcl

/-- The plain parameters of a formula with the gadget count `T`. -/
noncomputable def mkPlain (ν C T : ℕ) (hC : 1 ≤ C) (Φ : Finset (Clause ν))
    (hne : ∀ Cl ∈ Φ, Cl.Nonempty)
    (hdist : ∀ Cl ∈ Φ, ∀ l ∈ Cl, ∀ l' ∈ Cl, l.1 = l'.1 → l = l')
    (hcl : ∀ Cl ∈ Φ, Cl.card ≤ 3) : PlainParams (cnfD ν C hC Φ hne hdist) where
  C := C
  M := Mpl C (pr C ν) T
  h := hp C (Mpl C (pr C ν) T)
  hC := hC
  hM8 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (Mpl_ge _ _ _)
  hh := hp_prime _ _
  hhb := hp_ge _ _
  hπ := fun i => by
    have hle : pr C i.val ≤ pr C ν := pr_le_pr C (le_of_lt i.2)
    have hp1 : 1 ≤ pr C ν := (pr_prime C ν).one_lt.le
    have h1 : pr C ν ≤ pr C ν ^ 3 := Nat.le_self_pow (by norm_num) _
    have h2 := Mpl_ge C (pr C ν) T
    have h3 : pr C ν ^ 3 + 1 ≤ max (max (8 * C) (pr C ν ^ 3 + 1)) T :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    exact ⟨pr_gt C i.val, by show pr C i.val + 1 ≤ Mpl C (pr C ν) T; omega⟩
  hπM := fun i hd => by
    have h2 := pr_gt C i.val
    have := Mpl_prime_dvd _ _ _ _ (pr_prime C i.val) hd
    omega
  h3M := fun hd => by
    have := Mpl_prime_dvd _ _ _ _ Nat.prime_three hd
    omega
  hq := fun Cl hCl => by
    have hp1 : 1 ≤ pr C ν := (pr_prime C ν).one_lt.le
    have hb := qC_le_pow ν C (cnfD ν C hC Φ hne hdist) (pr C ν) hp1
      (fun i => pr_le_pr C (le_of_lt i.2)) Cl (hcl Cl hCl)
    have h3 : pr C ν ^ 3 + 1 ≤ max (max (8 * C) (pr C ν ^ 3 + 1)) T :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have h2 := Mpl_ge C (pr C ν) T
    omega

/-! ## 4. Theorem G1 -/

/-- The `(2C+ν)`-th prime is polynomially bounded (`CxGap.nth_prime_le`). -/
lemma pr_le_poly (C ν : ℕ) :
    pr C ν ≤ 2 * (2 * C + ν + 2) * (2 * Nat.size (2 * C + ν + 1) + 1) := nth_prime_le _

/-- **Theorem G1 (plain systems, with sizes).**  For `C ≥ 1`, `a ≥ aLean C + 1` and every 3-CNF formula
`Φ` on `ν` variables there are `V` and `M` with `|V| + 1 = a M`,
`M ≤ 2 max(8C, p_ν^3 + 1, T)`, `T = ν + 2C(ν p_ν + m) + 1` (`p_ν = pr C ν`, `m = |Φ|`), such that
`Φ` satisfiable gives `ML(V) = a/(|V|+1)` and `Φ` unsatisfiable gives `ML(V) < a/(C(|V|+1))`.
Existence statement only (see `GapRedSem`). -/
theorem G1_plain_sz (C : ℕ) (hC : 1 ≤ C) (a : ℕ) (ha : aLean C + 1 ≤ a) (ν : ℕ)
    (Φ : Finset (Clause ν)) (hne : ∀ Cl ∈ Φ, Cl.Nonempty)
    (hdist : ∀ Cl ∈ Φ, ∀ l ∈ Cl, ∀ l' ∈ Cl, l.1 = l'.1 → l = l')
    (hcl : ∀ Cl ∈ Φ, Cl.card ≤ 3) :
    ∃ (V : Finset ℕ) (M : ℕ),
      8 * C ≤ M ∧
      M ≤ 2 * max (max (8 * C) (pr C ν ^ 3 + 1)) (ν + 2 * C * (ν * pr C ν + Φ.card) + 1) ∧
      V.card + 1 = a * M ∧ (Sat Φ → GapYes V a) ∧ (¬ Sat Φ → GapNo V a C) := by
  set T : ℕ := ν + 2 * C * (ν * pr C ν + Φ.card) + 1 with hT
  set A := mkPlain ν C T hC Φ hne hdist hcl with hA
  have hPm : ∀ i : Fin ν, (cnfD ν C hC Φ hne hdist).π i ≤ pr C ν :=
    fun i => pr_le_pr C (le_of_lt i.2)
  have hcard := A.card_toGP_le (pr C ν) hPm
  have hMge : T ≤ A.M := le_trans (le_max_right _ _) (Mpl_ge C (pr C ν) T)
  have hM1 : 1 ≤ A.M := by have := A.hM8; omega
  have hhle : A.h ≤ 2 * (4 * C * (2 * C + 1) * A.M) := hp_le C A.M hC hM1
  have hX1 : 1 ≤ 4 * C * (2 * C + 1) * A.M :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hG : (ν + 2 * C * (ν * pr C ν + Φ.card)) + 1 ≤ A.M := hMge
  have hnum : A.toGP.V.card + 1 ≤ a * A.M :=
    count_arith (Nat.clog 3 (Bp C) + 1) C A.M (4 * C * (2 * C + 1) * A.M) A.h
      (ν + 2 * C * (ν * pr C ν + Φ.card)) a _ rfl hhle hX1 hG
      (by unfold aLean at ha; omega) hcard
  obtain ⟨V, hVc, hy, hn⟩ := A.plain_pad a (by unfold aLean at ha; omega) hnum
  exact ⟨V, A.M, A.hM8, Mpl_le C (pr C ν) T hC, hVc, hy, hn⟩

/-- **Theorem G1 (plain systems), existence form.**  For every integer `C ≥ 1` and every `a ≥ aLean C + 1`,
`GapRedSem a C` holds: for every 3-CNF formula there EXISTS a speed set `V` with `ML(V) = a/(n+1)` if the formula
is satisfiable and `ML(V) < a/(C(n+1))` otherwise.  No computability and no running time are asserted, and no
hardness: by `SemTrivial.gapRedSem_iff_exists_yes` this is equivalent to the existence of one yes instance.  The
construction behind it is made effective in `PTimeMap.G1_PT` and gives hardness in `NPHard.gap_np_hard`.
`aLean 2 = 52`. -/
theorem G1_plain (C : ℕ) (hC : 1 ≤ C) (a : ℕ) (ha : aLean C + 1 ≤ a) : GapRedSem a C := by
  intro ν Φ hne hdist hcl
  obtain ⟨V, M, _, _, _, hy, hn⟩ := G1_plain_sz C hC a ha ν Φ hne hdist hcl
  exact ⟨V, hy, hn⟩

end GapHardness

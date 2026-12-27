/-
# The list-level objects of the polynomial-time gap map (P1, part 2).   STATUS: written, NOT compiled.

The released machinery (`CxGap3`, `CxGap5`) fixes `ν = C` (number of variables = gap factor).  For the gap
theorem `C` is a FIXED constant and `ν` is the number of variables of the input, so the objects that tie the
two together are re-defined with two parameters, the rest (`primeAtIdx`, `peL`, `psL`, `qL`, `rrL`, `c0L`,
`cfunC`, `Inp.famV`, `dedupL`, ...) is reused unchanged.

* `NlimG C ν`            sieve limit with `nth Prime (2C + ν) ≤ NlimG C ν + 1`.
* `varPrimesG N C ν`     the sieve primes of index in `[2C, 2C + ν)`: the primes `pr C i`, `i < ν`.
* `loG`, `hcG`           the prime `h = hp C M` as a bounded search (`hcG_eq`).
* `yClG`, `yUnG`, `YslG` the exclusion list; ALL offsets are `1` (the plain system: moduli `≤ M - 1`),
                         so the offset search `jjSel` of `CxGap4` is not needed.
-/
import Mathlib
import LRSpectrumFull.CxGap5d

namespace GapHardness

open LonelyCx LonelyCxGap LonelyNP LonelyNPGap LonelyNPRegime LonelyNPGap2

/-! ## 1. The sieve limit and the variable primes -/

/-- The sieve limit for `ν` variables and gap factor `C`. -/
def NlimG (C ν : ℕ) : ℕ := 2 * (2 * C + ν + 2) * (2 * Nat.size (2 * C + ν + 1) + 1)

lemma nth_le_NlimG (C ν : ℕ) : Nat.nth Nat.Prime (2 * C + ν) ≤ NlimG C ν + 1 :=
  le_trans (nth_prime_le (2 * C + ν)) (Nat.le_add_right _ 1)

lemma pr_le_NlimG (C ν : ℕ) : pr C ν ≤ NlimG C ν + 1 := by
  unfold pr
  exact nth_le_NlimG C ν

/-- A polynomial bound for the sieve limit. -/
def bNG (C ν : ℕ) : ℕ := 2 * (2 * C + ν + 2) * (2 * (2 * C + ν + 1) + 1)

lemma NlimG_le (C ν : ℕ) : NlimG C ν ≤ bNG C ν := by
  unfold NlimG bNG
  have := size_le_self (2 * C + ν + 1)
  exact Nat.mul_le_mul_left _ (by omega)

lemma primeAtIdx_prG (C ν v : ℕ) (hv : v < ν) :
    primeAtIdx (NlimG C ν) (2 * C + v) = pr C v := by
  have h1 : pr C v ≤ pr C ν := pr_le_pr C hv.le
  exact primeAtIdx_eq _ _ (h1.trans (pr_le_NlimG C ν))

lemma primeAtIdx_prG' (C ν : ℕ) : primeAtIdx (NlimG C ν) (2 * C + ν) = pr C ν :=
  primeAtIdx_eq _ _ (pr_le_NlimG C ν)

/-- The primes of the variables `0, …, ν-1`: the sieve primes with index in `[2C, 2C + ν)`. -/
def varPrimesG (N C ν : ℕ) : List ℕ :=
  (primesTo N).filter fun p => decide (2 * C ≤ cntLt N p) && decide (cntLt N p < 2 * C + ν)

lemma varPrimesG_nodup (N C ν : ℕ) : (varPrimesG N C ν).Nodup := (primesTo_nodup N).filter _

theorem mem_varPrimesG (N C ν : ℕ) (hN : Nat.nth Nat.Prime (2 * C + ν) ≤ N + 1) (p : ℕ) :
    p ∈ varPrimesG N C ν ↔ ∃ i, i < ν ∧ p = pr C i := by
  have hinf : (setOf Nat.Prime).Infinite := Nat.infinite_setOf_prime
  unfold varPrimesG
  rw [List.mem_filter, mem_primesTo]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp, hpN⟩, h1, h2⟩
    rw [cntLt_eq _ _ hpN] at h1 h2
    refine ⟨Nat.count Nat.Prime p - 2 * C, by omega, ?_⟩
    unfold pr
    have : 2 * C + (Nat.count Nat.Prime p - 2 * C) = Nat.count Nat.Prime p := by omega
    rw [this, Nat.nth_count hp]
  · rintro ⟨i, hi, rfl⟩
    have hle : pr C i ≤ Nat.nth Nat.Prime (2 * C + ν) :=
      (Nat.nth_monotone hinf (by omega : 2 * C + i ≤ 2 * C + ν))
    have hN' : pr C i ≤ N + 1 := hle.trans hN
    have hc : cntLt N (pr C i) = 2 * C + i := by
      rw [cntLt_eq _ _ hN']
      exact Nat.count_nth_of_infinite hinf _
    exact ⟨⟨pr_prime C i, hN'⟩, by omega, by omega⟩

/-! ## 2. The prime `h` as a bounded search -/

def loG (C M : ℕ) : ℕ := 4 * C * (2 * C + 1) * M

/-- `h`: the least prime in `[lo, 2 lo]`, `lo = 4C(2C+1)M`. -/
def hcG (C M : ℕ) : ℕ :=
  selMin ((List.range (loG C M + 1)).map (· + loG C M)) fun p =>
    decide (2 ≤ p) && divTest (2 * loG C M) p

theorem hcG_eq (C M : ℕ) (hC : 1 ≤ C) (hM : 1 ≤ M) : hcG C M = hp C M := by
  have hge := hp_ge C M
  have hle := hp_le C M hC hM
  have hlo : loG C M = 4 * C * (2 * C + 1) * M := rfl
  unfold hcG
  refine selMin_eq (hcC_list_nodup _) ?_ ?_ ?_
  · rw [mem_hcC_list]; omega
  · have hpr := hp_prime C M
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hpr.two_le, (divTest_iff _ _ hpr.two_le (by omega)).2 hpr⟩
  · intro d hd hPd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hPd
    obtain ⟨hd2, hdt⟩ := hPd
    rw [mem_hcC_list] at hd
    have hdp := (divTest_iff _ _ hd2 (by omega)).1 hdt
    exact Nat.find_min' (exists_hp (4 * C * (2 * C + 1) * M)) ⟨hdp, by omega⟩

lemma hcG_le (C M : ℕ) : hcG C M ≤ 2 * loG C M :=
  selMin_le (hcC_list_nodup _) (fun x hx => ((mem_hcC_list _ _).1 hx).2)

/-! ## 3. The exclusion list (offsets all `1`) -/

/-- The exclusion `(c0, q, 1)` of a clause. -/
def yClG (N C Qm Rh h : ℕ) (cl : List Lit) : ℕ × ℕ × ℕ :=
  (c0L N C Qm Rh h cl, qL N C cl, 1)

/-- The unary exclusions: for every variable prime `p` and `3 ≤ r < p` the triple `(c_{r,p}, p, 1)`. -/
def yUnG (N C ν Rh h : ℕ) : List (ℕ × ℕ × ℕ) :=
  (varPrimesG N C ν).flatMap fun p =>
    ((List.range (N + 2)).filter fun r => decide (3 ≤ r) && decide (r < p)).map
      fun r => (cfunC Rh h r p, p, 1)

/-- All exclusions. -/
def YslG (N C ν Qm Rh h : ℕ) (φ : Form) : List (ℕ × ℕ × ℕ) :=
  yUnG N C ν Rh h ++ φ.map (yClG N C Qm Rh h)

lemma mem_yUnG_iff (C ν Rh h : ℕ) (t : ℕ × ℕ × ℕ) :
    t ∈ yUnG (NlimG C ν) C ν Rh h ↔
      ∃ v, v < ν ∧ ∃ r, 3 ≤ r ∧ r < pr C v ∧ t = (cfunC Rh h r (pr C v), pr C v, 1) := by
  unfold yUnG
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, ht⟩
    obtain ⟨v, hv, rfl⟩ := (mem_varPrimesG (NlimG C ν) C ν (nth_le_NlimG C ν) p).1 hp
    rw [List.mem_map] at ht
    obtain ⟨r, hr, rfl⟩ := ht
    rw [List.mem_filter] at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    exact ⟨v, hv, r, hr.2.1, hr.2.2, rfl⟩
  · rintro ⟨v, hv, r, hr3, hrp, rfl⟩
    refine ⟨pr C v, (mem_varPrimesG (NlimG C ν) C ν (nth_le_NlimG C ν) _).2 ⟨v, hv, rfl⟩, ?_⟩
    rw [List.mem_map]
    refine ⟨r, ?_, rfl⟩
    rw [List.mem_filter]
    have h1 : pr C v ≤ pr C ν := pr_le_pr C hv.le
    have h2 := pr_le_NlimG C ν
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_range]
    exact ⟨by omega, hr3, hrp⟩

end GapHardness

#print axioms GapHardness.mem_varPrimesG
#print axioms GapHardness.hcG_eq
#print axioms GapHardness.mem_yUnG_iff

/-
# The primes of the variables: an explicit assignment with a quasi-linear bound.   STATUS: written, NOT compiled.

Seat LEAN_FIX1, 2026-12-27 (task 4).  The variable `i` gets the prime `piP i = Nat.nth Nat.Prime (i + 35)`.
* `piP_ge`        `i + 37 <= piP i`  (so every prime is `>= 37`, from `Nat.add_two_le_nth_prime`; no numeral computation).
* `piP_injective` distinct variables get distinct primes (`Nat.nth_injective`).
* `piP_le`        `piP i <= 2 (i+37) (2 size(i+36) + 1)`, i.e. `O(i log i)`; this is the ALREADY COMPILED
                  `LonelyCxGap.nth_prime_le` (CxGap.lean:351, proved there by the Chebyshev-type lcm bound on this
                  Mathlib), reindexed.  No new number theory is used here.
* `pMax ν`        a uniform bound for the first `ν + 1` primes: `pMax ν = 2 (ν+37) (2 size(ν+36) + 1)`.
* `pMax_le`       `pMax ν <= 4 (ν+37)^2` (crude polynomial form).
-/
import Mathlib
import LRSpectrumFull.CxGap

namespace ShiftedGap

/-- The prime attached to the variable of index `i`. -/
noncomputable def piP (i : ℕ) : ℕ := Nat.nth Nat.Prime (i + 35)

lemma piP_prime (i : ℕ) : (piP i).Prime := Nat.prime_nth_prime _

lemma piP_ge (i : ℕ) : i + 37 ≤ piP i := by
  have := Nat.add_two_le_nth_prime (i + 35)
  unfold piP
  omega

lemma piP_injective : Function.Injective piP := by
  intro i j h
  have := Nat.nth_injective Nat.infinite_setOf_prime h
  omega

lemma piP_le (i : ℕ) : piP i ≤ 2 * (i + 37) * (2 * Nat.size (i + 36) + 1) := by
  have h := LonelyCxGap.nth_prime_le (i + 35)
  have e1 : i + 35 + 2 = i + 37 := by omega
  have e2 : i + 35 + 1 = i + 36 := by omega
  rw [e1, e2] at h
  exact h

/-- A uniform bound for `piP i`, `i <= ν`. -/
def pMax (ν : ℕ) : ℕ := 2 * (ν + 37) * (2 * Nat.size (ν + 36) + 1)

lemma piP_le_pMax {i ν : ℕ} (h : i ≤ ν) : piP i ≤ pMax ν := by
  refine (piP_le i).trans ?_
  unfold pMax
  have h1 : Nat.size (i + 36) ≤ Nat.size (ν + 36) := Nat.size_le_size (by omega)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)

lemma pMax_le (ν : ℕ) : pMax ν ≤ 4 * (ν + 37) ^ 2 := by
  unfold pMax
  have hs : Nat.size (ν + 36) ≤ ν + 36 := Nat.size_le.2 Nat.lt_two_pow_self
  calc 2 * (ν + 37) * (2 * Nat.size (ν + 36) + 1)
      ≤ 2 * (ν + 37) * (2 * (ν + 36) + 1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 4 * (ν + 37) ^ 2 := by nlinarith

end ShiftedGap

#print axioms ShiftedGap.piP_le
#print axioms ShiftedGap.piP_injective

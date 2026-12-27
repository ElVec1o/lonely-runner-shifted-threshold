import Mathlib

/-!
# Numerical condition of the decoder: `J = O(C log C)` suffices

Seat LEAN_S1, 2026-12-26.  STATUS: written, NOT compiled.

With `K = 8C`, `G = 256 C`, `H = 32 C (K+J)`, `J = 256 C L`, `J/4 = 64 C L` the condition of
`ShiftedGap.decoder_exists`,
`(2H+1) (G-4)^(J/4) < G^(J/4)`, holds as soon as `16897 C² L < 2^L` (`decoder_num`, uses
`(1 - 1/(64C))^(64 C L) ≤ exp(-L)` and `2H + 1 ≤ 16897 C² L`).  `L = 4 (log₂ C + 1) + 40` satisfies it
(`decoder_L`), so `J = 256 C (4 (log₂ C + 1) + 40) = 1024 C (log₂ C + 1) + 10240 C`.
-/

namespace ShiftedGap

theorem decoder_num (C L g : ℕ) (hC : 2 ≤ C) (hL1 : 1 ≤ L) (hg : g = 64 * C * L)
    (hL : (16897 : ℝ) * (C : ℝ) ^ 2 * L < 2 ^ L) :
    (2 * (32 * C * (8 * C + 256 * C * L)) + 1) * (256 * C - 4) ^ g < (256 * C) ^ g := by
  have hCr : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hCpos : (0 : ℝ) < C := by linarith
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hG4 : 4 ≤ 256 * C := by omega
  suffices h : ((2 * (32 * C * (8 * C + 256 * C * L)) + 1 : ℕ) : ℝ) *
      (((256 * C - 4 : ℕ)) : ℝ) ^ g < (((256 * C : ℕ)) : ℝ) ^ g by
    exact_mod_cast h
  have e1 : (((256 * C - 4 : ℕ)) : ℝ) = 256 * (C : ℝ) - 4 := by
    rw [Nat.cast_sub hG4]; push_cast; ring
  have e2 : (((256 * C : ℕ)) : ℝ) = 256 * (C : ℝ) := by push_cast; ring
  have e3 : ((2 * (32 * C * (8 * C + 256 * C * L)) + 1 : ℕ) : ℝ) =
      512 * (C : ℝ) ^ 2 + 16384 * (C : ℝ) ^ 2 * L + 1 := by
    push_cast; ring
  have hbase : 256 * (C : ℝ) - 4 = (256 * C) * (1 - 1 / (64 * C)) := by
    first
    | (field_simp; ring)
    | field_simp
  have hexp : (1 - 1 / (64 * (C : ℝ))) ^ g ≤ Real.exp (-(L : ℝ)) := by
    have h0 : 0 ≤ 1 - 1 / (64 * (C : ℝ)) := by
      have : 1 / (64 * (C : ℝ)) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith
    have h1 : 1 - 1 / (64 * (C : ℝ)) ≤ Real.exp (-(1 / (64 * (C : ℝ)))) := by
      have := Real.add_one_le_exp (-(1 / (64 * (C : ℝ))))
      linarith
    calc (1 - 1 / (64 * (C : ℝ))) ^ g ≤ (Real.exp (-(1 / (64 * (C : ℝ))))) ^ g := by
          first
          | exact pow_le_pow_left h0 h1 g
          | exact pow_le_pow_left₀ h0 h1 g
      _ = Real.exp (-(L : ℝ)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          rw [hg]; push_cast
          first
          | (field_simp; ring)
          | field_simp
  have hX0 : 0 ≤ 512 * (C : ℝ) ^ 2 + 16384 * (C : ℝ) ^ 2 * L + 1 := by positivity
  have hlt : 512 * (C : ℝ) ^ 2 + 16384 * (C : ℝ) ^ 2 * L + 1 < Real.exp L := by
    have hC2 : (1 : ℝ) ≤ (C : ℝ) ^ 2 := by nlinarith
    have hCL : (1 : ℝ) ≤ (C : ℝ) ^ 2 * L := by nlinarith
    have h3 : (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 2 * L := by nlinarith
    have h2L : (2 : ℝ) ^ L ≤ Real.exp L := by
      calc (2 : ℝ) ^ L ≤ (Real.exp 1) ^ L := by
            have he : (2 : ℝ) ≤ Real.exp 1 := by
              have := Real.add_one_le_exp (1 : ℝ); linarith
            first
            | exact pow_le_pow_left (by norm_num) he L
            | exact pow_le_pow_left₀ (by norm_num) he L
        _ = Real.exp L := by rw [← Real.exp_nat_mul]; simp
    nlinarith [hL, h2L, h3, hCL]
  have hmain : (512 * (C : ℝ) ^ 2 + 16384 * (C : ℝ) ^ 2 * L + 1) * Real.exp (-(L : ℝ)) < 1 := by
    have h := mul_lt_mul_of_pos_right hlt (Real.exp_pos (-(L : ℝ)))
    rw [← Real.exp_add] at h
    simpa using h
  rw [e1, e2, e3, hbase, mul_pow (256 * (C : ℝ)) (1 - 1 / (64 * (C : ℝ))) g]
  have hGg : (0 : ℝ) < (256 * (C : ℝ)) ^ g := pow_pos (by linarith) g
  generalize (512 * (C : ℝ) ^ 2 + 16384 * (C : ℝ) ^ 2 * L + 1) = X at hmain hX0 ⊢
  calc X * ((256 * (C : ℝ)) ^ g * (1 - 1 / (64 * (C : ℝ))) ^ g)
      = (256 * (C : ℝ)) ^ g * (X * (1 - 1 / (64 * (C : ℝ))) ^ g) := by ring
    _ ≤ (256 * (C : ℝ)) ^ g * (X * Real.exp (-(L : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hX0) hGg.le
    _ < (256 * (C : ℝ)) ^ g * 1 := mul_lt_mul_of_pos_left hmain hGg
    _ = (256 * (C : ℝ)) ^ g := mul_one _

theorem decoder_L (C : ℕ) (hC : 2 ≤ C) :
    (16897 : ℝ) * (C : ℝ) ^ 2 * ((4 * (Nat.log 2 C + 1) + 40 : ℕ) : ℝ) <
      2 ^ (4 * (Nat.log 2 C + 1) + 40) := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = Nat.log 2 C + 1 := ⟨_, rfl⟩
  have hCa : C < 2 ^ a := by
    rw [ha]; exact Nat.lt_pow_succ_log_self (by norm_num) C
  rw [← ha]
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 ^ a := ⟨_, rfl⟩
  have haP : a < P := by
    rw [hP]
    first
    | exact Nat.lt_two_pow_self
    | exact Nat.lt_two_pow a
    | exact Nat.lt_pow_self (by norm_num) a
  have hP2 : 2 ≤ P := by omega
  have hCP : C < P := by rw [hP]; exact hCa
  have h4a : (2 : ℕ) ^ (4 * a) = P ^ 4 := by rw [hP, ← pow_mul, mul_comm]
  have h2pow : (2 : ℕ) ^ (4 * a + 40) = 2 ^ 40 * P ^ 4 := by rw [pow_add, h4a, mul_comm]
  have h1 : C ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left hCP.le 2
  have h2 : 4 * a + 40 ≤ 44 * P := by omega
  have hnat : 16897 * C ^ 2 * (4 * a + 40) < 2 ^ (4 * a + 40) := by
    calc 16897 * C ^ 2 * (4 * a + 40) ≤ 16897 * P ^ 2 * (44 * P) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
      _ = 743468 * P ^ 3 := by ring
      _ < 2 ^ 40 * P ^ 4 := by
          have h3 : 0 < P ^ 3 := pow_pos (by omega) 3
          have h4 : 2 * P ^ 3 ≤ P * P ^ 3 := Nat.mul_le_mul_right _ hP2
          nlinarith [h3, h4]
      _ = 2 ^ (4 * a + 40) := h2pow.symm
  exact_mod_cast hnat

end ShiftedGap

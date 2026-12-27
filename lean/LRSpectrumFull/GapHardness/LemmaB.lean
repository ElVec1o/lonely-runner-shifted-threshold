/-
# Lemma B: the fractional states of the long clock satisfy `b ≤ C`.   STATUS: written, NOT compiled.

Paper A (`lem:longclock`) proves `b ≤ 2C - 1`; OPUS_GAP1 Lemma B (hand proof, 6 lines; checked
numerically by TESTS_GAP1 S1: 163 configurations, 0 exceptions) sharpens this to `b ≤ C`.

* `exists_inv`        : a representative `j ∈ [1, q)` of the inverse of `a` modulo `q` (`gcd (a, q) = 1`).
* `not_dvd_of`        : `j a = c + m q`, `c = ±1`, `M ∣ q`, `M ≥ 2` imply `M ∤ j`.
* `abs_le_inv`        : the elementary real inequality of the proof.
* `long_clock_B`      : the long clock lemma with conclusion `b ≤ C` (same hypotheses as `long_clock`).
* `clock_decode_B`    : the chain step of Proposition `longgap(b)` with `B` divisible by `1..C` only,
                        and the chain hypothesis `(g+1) C^2 ≤ N` (copy of `clock_decode` with `2C-1` replaced
                        by `C`; the body is verbatim the original, only the bound `E` changes).

The system-level consequence (the structure `GSysB`, with `B' = lcm(1..C)`, and its soundness, which
gives `a_2 = 28` instead of `32` in the paper's constants) is NOT in this file; see `MISSING.md`, item L3.
-/
import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.LonelyNPGap

open LonelyNP LonelyNPGap

namespace GapHardness

lemma exists_inv (a : ℤ) (q : ℕ) (hq : 2 ≤ q) (hg : Int.gcd a (q : ℤ) = 1) :
    ∃ j : ℕ, 1 ≤ j ∧ j < q ∧ ∃ m : ℤ, (j : ℤ) * a = 1 + m * q := by
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.2 hg
  have hq0 : (0 : ℤ) < q := by exact_mod_cast (by omega : 0 < q)
  have h1 : 0 ≤ u % (q : ℤ) := Int.emod_nonneg u hq0.ne'
  have h2 : u % (q : ℤ) < q := Int.emod_lt_of_pos u hq0
  have hj : (((u % (q : ℤ)).toNat : ℕ) : ℤ) = u % (q : ℤ) := Int.toNat_of_nonneg h1
  have hrel : (((u % (q : ℤ)).toNat : ℕ) : ℤ) * a = 1 + (-(v + (u / (q : ℤ)) * a)) * q := by
    rw [hj, Int.emod_def]
    linear_combination huv
  refine ⟨(u % (q : ℤ)).toNat, ?_, ?_, _, hrel⟩
  · by_contra hlt
    have h0 : (u % (q : ℤ)).toNat = 0 := by omega
    rw [h0] at hrel
    have hd : (q : ℤ) ∣ 1 := ⟨v + (u / (q : ℤ)) * a, by push_cast at hrel; linarith⟩
    have := Int.eq_one_of_dvd_one hq0.le hd
    omega
  · have : ((u % (q : ℤ)).toNat : ℤ) < q := by rw [hj]; exact h2
    exact_mod_cast this

lemma not_dvd_of (M q j : ℕ) (a m c : ℤ) (hMq : M ∣ q) (hc : c = 1 ∨ c = -1) (hM : 2 ≤ M)
    (h : (j : ℤ) * a = c + m * q) : ¬ M ∣ j := by
  intro hd
  have h1 : (M : ℤ) ∣ (j : ℤ) * a := Dvd.dvd.mul_right (by exact_mod_cast hd) a
  have h2 : (M : ℤ) ∣ m * (q : ℤ) := Dvd.dvd.mul_left (by exact_mod_cast hMq) m
  have h3 : (M : ℤ) ∣ (j : ℤ) * a - m * q := dvd_sub h1 h2
  rw [show (j : ℤ) * a - m * q = c by linarith] at h3
  have hM0 : (0 : ℤ) ≤ M := Nat.cast_nonneg M
  rcases hc with rfl | rfl
  · have := Int.eq_one_of_dvd_one hM0 h3
    omega
  · have := Int.eq_one_of_dvd_one hM0 (dvd_neg.1 h3)
    omega

lemma abs_le_inv (w : ℝ) (hw : 0 < w) (c : ℝ) (hc : c = 1 ∨ c = -1) (e : ℝ) (hce : c * e ≤ 0)
    (he : |e| ≤ w) : |c * w + e| ≤ w := by
  obtain ⟨h1, h2⟩ := abs_le.1 he
  rcases hc with rfl | rfl
  · exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Lemma B** (OPUS_GAP1 §2.2): in the long clock lemma the denominator factor `b` is at most `C`. -/
theorem long_clock_B (M C N : ℕ) (hM : 2 ≤ M) (hC : 1 ≤ C) (hN : 2 * C * M ≤ N) (x : ℝ)
    (hx : ∀ j : ℕ, 1 ≤ j → j ≤ N → ¬ M ∣ j → 1 / ((C : ℝ) * M) ≤ dist1 ((j : ℝ) * x)) :
    ∃ a : ℤ, ∃ b : ℕ, 1 ≤ b ∧ b ≤ C ∧ Int.gcd a ((M : ℤ) * b) = 1 ∧
      ∃ θ : ℝ, x = (a : ℝ) / (M * b) + θ ∧ |θ| < 1 / ((M : ℝ) * b * N) := by
  obtain ⟨a, b, hb1, hb2, hg, θ, hxθ, hθ⟩ := long_clock M C N hM hC hN x hx
  refine ⟨a, b, hb1, ?_, hg, θ, hxθ, hθ⟩
  -- the modulus q = M b
  set q : ℕ := M * b with hqdef
  have hq2 : 2 ≤ q := by
    have : 1 * 2 ≤ b * M := Nat.mul_le_mul hb1 hM
    rw [hqdef]; nlinarith
  have hqN : q ≤ N := by
    have h1 : b ≤ 2 * C := by omega
    calc q = M * b := rfl
      _ ≤ M * (2 * C) := Nat.mul_le_mul_left _ h1
      _ = 2 * C * M := by ring
      _ ≤ N := hN
  have hqcast : ((q : ℕ) : ℤ) = (M : ℤ) * b := by rw [hqdef, Nat.cast_mul]
  have hgq : Int.gcd a (q : ℤ) = 1 := by rw [hqcast]; exact hg
  have hMq : M ∣ q := Dvd.intro _ rfl
  obtain ⟨j0, hj01, hj0q, m0, hm0⟩ := exists_inv a q hq2 hgq
  -- j1 = q - j0
  have hj1 : 1 ≤ q - j0 := by omega
  have hm1 : ((q - j0 : ℕ) : ℤ) * a = -1 + (a - m0) * q := by
    have : ((q - j0 : ℕ) : ℤ) = (q : ℤ) - j0 := by
      rw [Nat.cast_sub hj0q.le]
    rw [this]
    linear_combination (-1 : ℤ) * hm0
  have hq0 : (0 : ℝ) < (M : ℝ) * b := by
    have h1 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have h2 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    exact mul_pos h1 h2
  have hqNr : (M : ℝ) * b ≤ N := by exact_mod_cast hqN
  have hNr : (0 : ℝ) < N := lt_of_lt_of_le hq0 hqNr
  -- one clock speed j with `dist1 (j x) ≤ 1/(M b)`
  have key : ∀ (j : ℕ) (c m : ℤ), 1 ≤ j → j < q → (c = 1 ∨ c = -1) →
      (j : ℤ) * a = c + m * q → (c : ℝ) * θ ≤ 0 → dist1 ((j : ℝ) * x) ≤ 1 / ((M : ℝ) * b) := by
    intro j c m hj1' hjq hc hja hcθ
    have hqr : ((q : ℕ) : ℝ) = (M : ℝ) * b := by rw [hqdef, Nat.cast_mul]
    have hja' : (j : ℝ) * a = c + m * ((M : ℝ) * b) := by
      have h := congrArg (Int.cast : ℤ → ℝ) hja
      push_cast at h
      rw [hqr] at h
      exact h
    have hjr : (j : ℝ) ≤ (M : ℝ) * b := by
      have : j ≤ q := hjq.le
      rw [hqdef] at this
      exact_mod_cast this
    have hq0' : (M : ℝ) * b ≠ 0 := hq0.ne'
    have hN0 : (N : ℝ) ≠ 0 := hNr.ne'
    have hkey : (j : ℝ) * x - m = (c : ℝ) * (1 / ((M : ℝ) * b)) + j * θ := by
      have h1 : (j : ℝ) * x = ((j : ℝ) * a) / ((M : ℝ) * b) + j * θ := by rw [hxθ]; ring
      have e : ((c : ℝ) + m * ((M : ℝ) * b)) / ((M : ℝ) * b) = (c : ℝ) * (1 / ((M : ℝ) * b)) + m := by
        field_simp
      rw [h1, hja', e]
      ring
    have he : |(j : ℝ) * θ| ≤ 1 / ((M : ℝ) * b) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
      calc (j : ℝ) * |θ| ≤ ((M : ℝ) * b) * (1 / ((M : ℝ) * b * N)) :=
            mul_le_mul hjr hθ.le (abs_nonneg _) hq0.le
        _ = 1 / (N : ℝ) := by field_simp
        _ ≤ 1 / ((M : ℝ) * b) := one_div_le_one_div_of_le hq0 hqNr
    have hce : (c : ℝ) * ((j : ℝ) * θ) ≤ 0 := by
      have : (c : ℝ) * ((j : ℝ) * θ) = (j : ℝ) * ((c : ℝ) * θ) := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) hcθ
    have hcr : (c : ℝ) = 1 ∨ (c : ℝ) = -1 := by
      rcases hc with h | h
      · left; rw [h]; simp
      · right; rw [h]; simp
    calc dist1 ((j : ℝ) * x) ≤ |(j : ℝ) * x - m| := dist1_le_int _ _
      _ = |(c : ℝ) * (1 / ((M : ℝ) * b)) + j * θ| := by rw [hkey]
      _ ≤ 1 / ((M : ℝ) * b) := abs_le_inv _ (one_div_pos.2 hq0) _ hcr _ hce he
  -- choose the sign
  have hmain : ∃ j : ℕ, 1 ≤ j ∧ j ≤ N ∧ ¬ M ∣ j ∧ dist1 ((j : ℝ) * x) ≤ 1 / ((M : ℝ) * b) := by
    rcases le_or_gt 0 θ with hθ0 | hθ0
    · refine ⟨q - j0, hj1, by omega, ?_, key (q - j0) (-1) (a - m0) hj1 (by omega) (Or.inr rfl) hm1 ?_⟩
      · exact not_dvd_of M q (q - j0) a (a - m0) (-1) hMq (Or.inr rfl) hM hm1
      · push_cast; linarith
    · refine ⟨j0, hj01, by omega, ?_, key j0 1 m0 hj01 hj0q (Or.inl rfl) hm0 ?_⟩
      · exact not_dvd_of M q j0 a m0 1 hMq (Or.inl rfl) hM hm0
      · push_cast; linarith
  obtain ⟨j, hj1', hjN, hjM, hjd⟩ := hmain
  have h1 := hx j hj1' hjN hjM
  have h2 : 1 / ((C : ℝ) * M) ≤ 1 / ((M : ℝ) * b) := le_trans h1 hjd
  have hCM : (0 : ℝ) < (C : ℝ) * M := by
    have h1 : (0 : ℝ) < C := by exact_mod_cast hC
    have h2 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    exact mul_pos h1 h2
  have h3 : (M : ℝ) * b ≤ C * M := (one_div_le_one_div hCM hq0).1 h2
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have h4 : (b : ℝ) ≤ C := by
    by_contra hlt
    push_neg at hlt
    nlinarith [mul_pos hM0 (sub_pos.2 hlt)]
  exact_mod_cast h4

/-- The chain step of Proposition `longgap(b)` with the sharper bound `b ≤ C` (a copy of
`LonelyNPGap.clock_decode`, `2 C - 1` replaced by `C`). -/
theorem clock_decode_B (M C N g k B : ℕ) (hM : 2 ≤ M) (hC : 1 ≤ C) (hN : 2 * C * M ≤ N)
    (hg : 1 ≤ g) (hchain : 1 ≤ k → (g + 1) * C ^ 2 ≤ N)
    (hBd : ∀ b : ℕ, 1 ≤ b → b ≤ C → b ∣ B) (hNB : 2 * C * M * B ≤ N * g ^ k) (y : ℝ)
    (hx : ∀ i : ℕ, i ≤ k → ∀ j : ℕ, 1 ≤ j → j ≤ N → ¬ M ∣ j →
      1 / ((C : ℝ) * M) ≤ dist1 (((g ^ i * j : ℕ) : ℝ) * y)) :
    ∃ s : ℤ, ∃ σ : ℝ, (M : ℝ) * B * y = s + σ ∧ |σ| < 1 / (2 * (C : ℝ) * M) := by
  have hex : ∀ i : ℕ, ∃ a : ℤ, ∃ b : ℕ, ∃ θ : ℝ, i ≤ k →
      (1 ≤ b ∧ b ≤ C ∧ (g : ℝ) ^ i * y = (a : ℝ) / (M * b) + θ ∧
        |θ| < 1 / ((M : ℝ) * b * N)) := by
    intro i
    by_cases hi : i ≤ k
    · obtain ⟨a, b, hb1, hb2, -, θ, hxθ, hθ⟩ := long_clock_B M C N hM hC hN ((g : ℝ) ^ i * y)
        (fun j h1 h2 h3 => by
          have := hx i hi j h1 h2 h3
          push_cast at this
          rw [show (j : ℝ) * ((g : ℝ) ^ i * y) = (g : ℝ) ^ i * j * y by ring]
          exact this)
      exact ⟨a, b, θ, fun _ => ⟨hb1, hb2, hxθ, hθ⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hi⟩
  choose a b θ h using hex
  have hgr : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hθk : ∀ i : ℕ, i ≤ k → θ i = (g : ℝ) ^ i * θ 0 := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hik : i ≤ k := by omega
      obtain ⟨hb1, hb1', hx1, hθ1⟩ := h i hik
      obtain ⟨hb2, hb2', hx2, hθ2⟩ := h (i + 1) hi
      have hE : 1 ≤ C := hC
      have key := chain_step M C g N hM hE (hchain (by omega)) (a i) (a (i + 1))
        (b i) (b (i + 1)) hb1 hb1' hb2 hb2' (θ i) (θ (i + 1)) hθ1 hθ2 (by
          rw [← hx1, ← hx2]; rw [pow_succ]; ring)
      rw [key, ih hik, pow_succ]; ring
  obtain ⟨hb1, hb1', hx0, hθ0⟩ := h 0 (Nat.zero_le _)
  obtain ⟨hbk1, hbk', hxk, hθkb⟩ := h k le_rfl
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hNr : (2 : ℝ) * C * M ≤ N := by exact_mod_cast hN
  have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hNpos : (0 : ℝ) < N := by nlinarith
  have hgk : (1 : ℝ) ≤ (g : ℝ) ^ k := one_le_pow₀ hgr
  have hgk0 : (0 : ℝ) < (g : ℝ) ^ k := by linarith
  -- bound on θ 0
  have hθ0b : |θ 0| < 1 / ((M : ℝ) * N * (g : ℝ) ^ k) := by
    have h1 : |θ k| = (g : ℝ) ^ k * |θ 0| := by
      rw [hθk k le_rfl, abs_mul, abs_of_pos hgk0]
    have hbk1r : (1 : ℝ) ≤ b k := by exact_mod_cast hbk1
    have h2 : 1 / ((M : ℝ) * b k * N) ≤ 1 / ((M : ℝ) * N) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_pos (by linarith : (0 : ℝ) < M) hNpos])
    have h3 : (g : ℝ) ^ k * |θ 0| < 1 / ((M : ℝ) * N) := by linarith
    rw [lt_div_iff₀ (by positivity)]
    have : |θ 0| < 1 / ((M : ℝ) * N) / (g : ℝ) ^ k := by
      rw [lt_div_iff₀ hgk0]; linarith
    calc |θ 0| * ((M : ℝ) * N * (g : ℝ) ^ k) = |θ 0| * (g : ℝ) ^ k * (M * N) := by ring
      _ < 1 / ((M : ℝ) * N) * (M * N) := by
        apply mul_lt_mul_of_pos_right _ (by positivity); linarith
      _ = 1 := by field_simp
  obtain ⟨B1, hB1⟩ := hBd (b 0) hb1 hb1'
  refine ⟨B1 * a 0, M * B * θ 0, ?_, ?_⟩
  · have hb0 : (0 : ℝ) < b 0 := by exact_mod_cast hb1
    have hBr : (B : ℝ) = b 0 * B1 := by rw [hB1]; push_cast; ring
    have : (g : ℝ) ^ 0 * y = y := by simp
    rw [this] at hx0
    rw [hx0, hBr]
    push_cast
    field_simp
  · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ M * B)]
    have hBr : (B : ℝ) * (2 * C * M) ≤ N * (g : ℝ) ^ k := by
      have : ((2 * C * M * B : ℕ) : ℝ) ≤ ((N * g ^ k : ℕ) : ℝ) := by exact_mod_cast hNB
      push_cast at this; linarith
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    have h1 : (M : ℝ) * B * |θ 0| ≤ M * B * (1 / ((M : ℝ) * N * (g : ℝ) ^ k)) :=
      mul_le_mul_of_nonneg_left hθ0b.le (by positivity)
    have h2 : (M : ℝ) * B * (1 / ((M : ℝ) * N * (g : ℝ) ^ k)) = B / (N * (g : ℝ) ^ k) := by
      field_simp
    have h3 : (B : ℝ) / (N * (g : ℝ) ^ k) ≤ 1 / (2 * C * M) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    -- strictness from hθ0b
    have h4 : (M : ℝ) * B * |θ 0| < M * B * (1 / ((M : ℝ) * N * (g : ℝ) ^ k)) ∨ (B : ℝ) = 0 := by
      rcases eq_or_lt_of_le hB0 with h0 | h0
      · right; exact h0.symm
      · left; exact mul_lt_mul_of_pos_left hθ0b (by positivity)
    rcases h4 with h4 | h4
    · linarith
    · rw [h4]; simp; positivity


/-! ### Chinese remainder helper -/


end GapHardness

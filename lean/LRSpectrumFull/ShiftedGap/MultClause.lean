import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.ShiftedHardness.ShiftPol
import LRSpectrumFull.ShiftedGap.Defs
import LRSpectrumFull.ShiftedGap.MultCount

/-!
# Multipliers for a clause modulus `Q = a b e` (MISSING M1, part 2: clause counting)

Seat LEAN_S1B, 2026-12-26.  STATUS: written, NOT compiled.

For pairwise distinct primes `a, b, e ≥ 37`, `Q = a b e` and any `ρ : ℤ`, at least 8 values `c < Q` satisfy

* `1 ≤ c`, `gcd(c, Q) = 1`, and
* `1/32 ≤ dist1 (c (x - ρ) / Q)` for every `x` with residues in `{1, 2}` modulo `a, b, e` and `x ≢ ρ (mod Q)`.

Proof (report, Lemma `ap:mult` (ii)): the residues `z < Q` with all three coordinates in `{1,2}` are at most
8 (CRT, `card_E_le`); for each such `z ≢ ρ` some prime `p ∈ {a, b, e}` does not divide `z - ρ`, and then at
most `13 Q / 148` values `c` are bad (`card_bad_clause`); the non-units are at most `3 Q / 37`
(`card_nonunit`).  Total bad `≤ 8 · 13 Q/148 + 3 Q/37 < 0.79 Q`, and `Q ≥ 37³`.
-/

open Finset LonelyNP
open scoped Classical

namespace ShiftedGap

/-- `x` has residue `1` or `2` modulo `p`. -/
def R12 (p : ℕ) (x : ℤ) : Prop := x % (p : ℤ) = 1 ∨ x % (p : ℤ) = 2

/-- At most 8 residues `z < Q = a b e` have all three coordinates in `{1, 2}`. -/
lemma card_E_le (Q a b e : ℕ) (hQ : Q = a * b * e) (hab : Nat.Coprime a b)
    (hae : Nat.Coprime a e) (hbe : Nat.Coprime b e) :
    ((Finset.range Q).filter
      (fun z : ℕ => R12 a (z : ℤ) ∧ R12 b (z : ℤ) ∧ R12 e (z : ℤ))).card ≤ 8 := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℤ × ℤ × ℤ,
      ∀ z, f z = ((z : ℤ) % (a : ℤ), (z : ℤ) % (b : ℤ), (z : ℤ) % (e : ℤ)) := ⟨_, fun _ => rfl⟩
  have hinj : Set.InjOn f (↑((Finset.range Q).filter
      (fun z : ℕ => R12 a (z : ℤ) ∧ R12 b (z : ℤ) ∧ R12 e (z : ℤ))) : Set ℕ) := by
    intro z hz z' hz' hzz
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hz hz'
    rw [hf, hf] at hzz
    simp only [Prod.mk.injEq] at hzz
    obtain ⟨h1, h2, h3⟩ := hzz
    have n1 : z ≡ z' [MOD a] :=
      (Int.natCast_modEq_iff).1 (show (z : ℤ) ≡ (z' : ℤ) [ZMOD (a : ℤ)] from h1)
    have n2 : z ≡ z' [MOD b] :=
      (Int.natCast_modEq_iff).1 (show (z : ℤ) ≡ (z' : ℤ) [ZMOD (b : ℤ)] from h2)
    have n3 : z ≡ z' [MOD e] :=
      (Int.natCast_modEq_iff).1 (show (z : ℤ) ≡ (z' : ℤ) [ZMOD (e : ℤ)] from h3)
    have n12 : z ≡ z' [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hab).1 ⟨n1, n2⟩
    have hcop : Nat.Coprime (a * b) e := Nat.Coprime.mul_left hae hbe
    have n123 : z ≡ z' [MOD a * b * e] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨n12, n3⟩
    have hz1 : z < a * b * e := by rw [← hQ]; exact hz.1
    have hz1' : z' < a * b * e := by rw [← hQ]; exact hz'.1
    have h := n123
    unfold Nat.ModEq at h
    rw [Nat.mod_eq_of_lt hz1, Nat.mod_eq_of_lt hz1'] at h
    exact h
  have hsub : ((Finset.range Q).filter
      (fun z : ℕ => R12 a (z : ℤ) ∧ R12 b (z : ℤ) ∧ R12 e (z : ℤ))).image f ⊆
      (({1, 2} : Finset ℤ) ×ˢ (({1, 2} : Finset ℤ) ×ˢ ({1, 2} : Finset ℤ))) := by
    intro w hw
    obtain ⟨z, hz, hzw⟩ := Finset.mem_image.1 hw
    have hzw' : f z = w := hzw
    subst hzw'
    rw [Finset.mem_filter] at hz
    obtain ⟨-, ha, hb, hc⟩ := hz
    rw [hf]
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨ha, hb, hc⟩
  have h1 := Finset.card_image_of_injOn hinj
  have h2 := Finset.card_le_card hsub
  have h3 : (({1, 2} : Finset ℤ) ×ˢ (({1, 2} : Finset ℤ) ×ˢ ({1, 2} : Finset ℤ))).card = 8 := by
    first
    | rfl
    | decide
    | simp [Finset.card_product]
  omega

/-- If `Q = a b e` does not divide `n`, one of the three primes does not divide `n`. -/
lemma exists_prime_not_dvd (Q a b e : ℕ) (hQ : Q = a * b * e) (hab : Nat.Coprime a b)
    (hae : Nat.Coprime a e) (hbe : Nat.Coprime b e) (n : ℤ) (h : ¬ (Q : ℤ) ∣ n) :
    ¬ (a : ℤ) ∣ n ∨ ¬ (b : ℤ) ∣ n ∨ ¬ (e : ℤ) ∣ n := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  apply h
  have c1 : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.2 hab
  have c2 : IsCoprime ((a : ℤ) * (b : ℤ)) (e : ℤ) :=
    IsCoprime.mul_left (Nat.isCoprime_iff_coprime.2 hae) (Nat.isCoprime_iff_coprime.2 hbe)
  have h12 : (a : ℤ) * (b : ℤ) ∣ n := c1.mul_dvd h1 h2
  have h123 : (a : ℤ) * (b : ℤ) * (e : ℤ) ∣ n := c2.mul_dvd h12 h3
  rw [hQ]
  exact_mod_cast h123

lemma exists_rep (Q : ℕ) (hQ : 0 < Q) (x : ℤ) :
    ∃ z : ℕ, z < Q ∧ (z : ℤ) = x % (Q : ℤ) := by
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ
  have h0 : 0 ≤ x % (Q : ℤ) := Int.emod_nonneg _ hQz.ne'
  have h1 : x % (Q : ℤ) < Q := Int.emod_lt_of_pos _ hQz
  have h2 : (((x % (Q : ℤ)).toNat : ℕ) : ℤ) = x % (Q : ℤ) := Int.toNat_of_nonneg h0
  refine ⟨(x % (Q : ℤ)).toNat, ?_, h2⟩
  have : (((x % (Q : ℤ)).toNat : ℕ) : ℤ) < (Q : ℤ) := by rw [h2]; exact h1
  exact_mod_cast this

lemma r12_mod (a Q : ℕ) (x : ℤ) (z : ℕ) (hdvd : (a : ℤ) ∣ (Q : ℤ)) (hz : (z : ℤ) = x % (Q : ℤ))
    (h : R12 a x) : R12 a (z : ℤ) := by
  unfold R12 at h ⊢
  rw [hz, Int.emod_emod_of_dvd x hdvd]
  exact h

/-- Replacing `x` by its residue `z` modulo `Q` does not change `dist1`. -/
lemma dist_rep (Q : ℕ) (hQ : 0 < Q) (c : ℕ) (ρ x : ℤ) (z : ℕ) (hz : (z : ℤ) = x % (Q : ℤ)) :
    dist1 ((c : ℝ) * ((x : ℝ) - ρ) / (Q : ℝ)) =
      dist1 ((((c : ℤ) * ((z : ℤ) - ρ) : ℤ) : ℝ) / (Q : ℝ)) := by
  have hdec := Int.emod_add_mul_ediv x (Q : ℤ)
  have hnum : (c : ℤ) * (x - ρ) =
      (c : ℤ) * ((z : ℤ) - ρ) + (Q : ℤ) * ((c : ℤ) * (x / (Q : ℤ))) := by
    linear_combination (-(c : ℤ)) * hdec + (-(c : ℤ)) * hz
  have h1 := dist1_div_add_mul ((c : ℤ) * ((z : ℤ) - ρ)) ((c : ℤ) * (x / (Q : ℤ))) Q hQ
  rw [← hnum] at h1
  have e2 : (c : ℝ) * ((x : ℝ) - ρ) / (Q : ℝ) = (((c : ℤ) * (x - ρ) : ℤ) : ℝ) / (Q : ℝ) := by
    first
    | (push_cast; ring)
    | push_cast
    | simp
  rw [e2]
  exact h1

/-- **Clause multipliers.**  At least 8 good `c` for the class `(ρ, Q)`, `Q = a b e`. -/
theorem exists_good_clause (Q a b e : ℕ) (hQ : Q = a * b * e) (ha : a.Prime) (hb : b.Prime)
    (he : e.Prime) (ha37 : 37 ≤ a) (hb37 : 37 ≤ b) (he37 : 37 ≤ e) (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) (ρ : ℤ) :
    8 ≤ ((Finset.range Q).filter (fun c : ℕ =>
      1 ≤ c ∧ Nat.Coprime c Q ∧
      ∀ x : ℤ, R12 a x → R12 b x → R12 e x → ¬ x ≡ ρ [ZMOD (Q : ℤ)] →
        (1 : ℝ) / 32 ≤ dist1 ((c : ℝ) * ((x : ℝ) - ρ) / (Q : ℝ)))).card := by
  have cab : Nat.Coprime a b := (Nat.coprime_primes ha hb).2 hab
  have cae : Nat.Coprime a e := (Nat.coprime_primes ha he).2 hae
  have cbe : Nat.Coprime b e := (Nat.coprime_primes hb he).2 hbe
  have hQ37 : 37 * 37 * 37 ≤ Q := by
    rw [hQ]; exact Nat.mul_le_mul (Nat.mul_le_mul ha37 hb37) he37
  have hQpos : 0 < Q := by omega
  have hadQ : (a : ℤ) ∣ (Q : ℤ) := ⟨(b : ℤ) * e, by rw [hQ]; push_cast; ring⟩
  have hbdQ : (b : ℤ) ∣ (Q : ℤ) := ⟨(a : ℤ) * e, by rw [hQ]; push_cast; ring⟩
  have hedQ : (e : ℤ) ∣ (Q : ℤ) := ⟨(a : ℤ) * b, by rw [hQ]; push_cast; ring⟩
  obtain ⟨G, hG⟩ : ∃ G : Finset ℕ, G = (Finset.range Q).filter (fun c : ℕ =>
      1 ≤ c ∧ Nat.Coprime c Q ∧
      ∀ x : ℤ, R12 a x → R12 b x → R12 e x → ¬ x ≡ ρ [ZMOD (Q : ℤ)] →
        (1 : ℝ) / 32 ≤ dist1 ((c : ℝ) * ((x : ℝ) - ρ) / (Q : ℝ))) := ⟨_, rfl⟩
  obtain ⟨NU, hNU⟩ : ∃ NU : Finset ℕ,
      NU = (Finset.range Q).filter (fun c : ℕ => ¬ Nat.Coprime c Q) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Finset ℕ, E = (Finset.range Q).filter
      (fun z : ℕ => R12 a (z : ℤ) ∧ R12 b (z : ℤ) ∧ R12 e (z : ℤ)) := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E' : Finset ℕ,
      E' = E.filter (fun z : ℕ => ¬ (z : ℤ) ≡ ρ [ZMOD (Q : ℤ)]) := ⟨_, rfl⟩
  obtain ⟨Bad, hBad⟩ : ∃ Bad : ℕ → Finset ℕ, ∀ z, Bad z = (Finset.range Q).filter
      (fun c : ℕ => dist1 ((((c : ℤ) * ((z : ℤ) - ρ) : ℤ) : ℝ) / (Q : ℝ)) < 1 / 32) :=
    ⟨_, fun _ => rfl⟩
  rw [← hG]
  -- cover of `range Q`
  have hcover : Finset.range Q ⊆ (G ∪ NU) ∪ E'.biUnion Bad := by
    intro c hc
    by_cases hcop : Nat.Coprime c Q
    · by_cases hgd : ∀ x : ℤ, R12 a x → R12 b x → R12 e x → ¬ x ≡ ρ [ZMOD (Q : ℤ)] →
          (1 : ℝ) / 32 ≤ dist1 ((c : ℝ) * ((x : ℝ) - ρ) / (Q : ℝ))
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        have hc1 : 1 ≤ c := by
          rcases Nat.eq_zero_or_pos c with h0 | h0
          · exfalso
            rw [h0] at hcop
            have := (Nat.coprime_zero_left Q).1 hcop
            omega
          · exact h0
        rw [hG, Finset.mem_filter]
        exact ⟨hc, hc1, hcop, hgd⟩
      · push_neg at hgd
        obtain ⟨x, hxa, hxb, hxe, hxn, hlt⟩ := hgd
        obtain ⟨z, hzQ, hz⟩ := exists_rep Q hQpos x
        have hzE : z ∈ E := by
          rw [hE, Finset.mem_filter, Finset.mem_range]
          exact ⟨hzQ, r12_mod a Q x z hadQ hz hxa, r12_mod b Q x z hbdQ hz hxb,
            r12_mod e Q x z hedQ hz hxe⟩
        have hzx : (z : ℤ) ≡ x [ZMOD (Q : ℤ)] := by
          rw [hz]; exact Int.mod_modEq x (Q : ℤ)
        have hzE' : z ∈ E' := by
          rw [hE', Finset.mem_filter]
          exact ⟨hzE, fun h => hxn (hzx.symm.trans h)⟩
        apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        refine ⟨z, hzE', ?_⟩
        rw [hBad z, Finset.mem_filter]
        refine ⟨hc, ?_⟩
        rw [← dist_rep Q hQpos c ρ x z hz]
        exact hlt
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      rw [hNU, Finset.mem_filter]
      exact ⟨hc, hcop⟩
  have hBadz : ∀ z ∈ E', 148 * (Bad z).card ≤ 13 * Q := by
    intro z hz
    rw [hE', Finset.mem_filter] at hz
    obtain ⟨hzE, hznot⟩ := hz
    have hnd : ¬ (Q : ℤ) ∣ ρ - (z : ℤ) := fun h => hznot ((Int.modEq_iff_dvd).2 h)
    rcases exists_prime_not_dvd Q a b e hQ cab cae cbe _ hnd with h | h | h
    · have := card_bad_clause Q ((z : ℤ) - ρ) a ha ha37 ⟨b * e, by rw [hQ]; ring⟩ hQpos
        (fun hd => h (dvd_sub_comm.1 hd))
      rw [hBad z]; exact this
    · have := card_bad_clause Q ((z : ℤ) - ρ) b hb hb37 ⟨a * e, by rw [hQ]; ring⟩ hQpos
        (fun hd => h (dvd_sub_comm.1 hd))
      rw [hBad z]; exact this
    · have := card_bad_clause Q ((z : ℤ) - ρ) e he he37 ⟨a * b, by rw [hQ]; ring⟩ hQpos
        (fun hd => h (dvd_sub_comm.1 hd))
      rw [hBad z]; exact this
  have hE8 : E.card ≤ 8 := by
    rw [hE]; exact card_E_le Q a b e hQ cab cae cbe
  have hE'8 : E'.card ≤ 8 := by
    have : E'.card ≤ E.card := by rw [hE']; exact Finset.card_filter_le _ _
    omega
  have hNUc : 37 * NU.card ≤ 3 * Q := by
    rw [hNU]; exact card_nonunit Q a b e hQ ha hb he ha37 hb37 he37
  have hS : (E'.biUnion Bad).card ≤ 8 * (13 * Q / 148) := by
    have h1 : (E'.biUnion Bad).card ≤ E'.card * (13 * Q / 148) :=
      Finset.card_biUnion_le_card_mul E' Bad (13 * Q / 148) (fun z hz =>
        (Nat.le_div_iff_mul_le (by norm_num)).2 (by have := hBadz z hz; linarith))
    exact h1.trans (Nat.mul_le_mul_right _ hE'8)
  have h1 : (Finset.range Q).card ≤ ((G ∪ NU) ∪ E'.biUnion Bad).card := Finset.card_le_card hcover
  have h2 := Finset.card_union_le (G ∪ NU) (E'.biUnion Bad)
  have h3 := Finset.card_union_le G NU
  rw [Finset.card_range] at h1
  omega

end ShiftedGap

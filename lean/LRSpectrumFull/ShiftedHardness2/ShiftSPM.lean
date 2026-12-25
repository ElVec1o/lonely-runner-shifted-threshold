import LRSpectrumFull.ShiftedHardness.ShiftAnchorS
import LRSpectrumFull.ShiftedHardness2.ShiftLift

/-!
# Theorem S+-: the two-sided anchor theorem (two-sided delta of Route R)

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  A continuous-integration build of this file is pending (see the repository README).  Mathematical source: Theorem S+- of the paper (two-sided anchor theorem).

An anchor `(U, sh)` with witness `a0/D`, a *perturbed* shift function `sh'` with `|sh' - sh| ≤ ε`
whose witness reads `≥ 1/N + ε`, and the pinning of the UNperturbed `(U, sh)` at margin `η'`
(`ε + η ≤ η'`, `(D+1) η' ≤ 1/N`).  For a `CovSys` all of whose moduli are `≤ N - 1` the instance
`sInst U L D cc S` with shifts `sShift U sh' ...` satisfies

* `s2_yes`: some integer avoiding all classes gives `LonelyS (1/N + ε)`;
* `s2_no`: covering classes give `¬ LonelyS (1/N - η)`;
* `s2_exact`: if every time has an unperturbed anchor runner within `1/N`, nothing above `1/N + ε`
  is lonely; `s2_isMLS`: the exact value `1/N + ε`.
`shAnchor2_of_lift` builds the perturbed anchor from Lemma L (`ShiftLift`).
-/

open Finset LonelyNP

namespace ShiftedHardness

/-- Two-sided anchor data. -/
structure ShAnchor2 (U : Finset ℕ) (sh sh' : ℕ → ℝ) (N D : ℕ) (ε η η' : ℝ) (a0 : ℤ) : Prop where
  hN : 3 ≤ N
  hD : 1 ≤ D
  hε : 0 ≤ ε
  hη : 0 < η
  hεη : ε + η ≤ η'
  hηD : ((D : ℝ) + 1) * η' ≤ 1 / (N : ℝ)
  hεN : ε ≤ 1 / ((N : ℝ) * ((N : ℝ) - 1))
  wit : ∀ u ∈ U, 1 / (N : ℝ) + ε ≤ dist1 ((a0 : ℝ) / D * (u : ℝ) + sh' u)
  lip : ∀ u ∈ U, |sh' u - sh u| ≤ ε
  pin : ∀ x : ℝ, (∀ u ∈ U, 1 / (N : ℝ) - η' ≤ dist1 (x * u + sh u)) →
    ∃ a : ℤ, |x - (a : ℝ) / D| ≤ η'

/-- Moduli `≤ N - 1` give gadget readings `≥ 1/N + ε`. -/
lemma gad_ge {N : ℕ} {ε : ℝ} {Q : ℕ} (hN : 3 ≤ N) (hQ2 : 2 ≤ Q) (hQ : Q + 1 ≤ N)
    (hεN : ε ≤ 1 / ((N : ℝ) * ((N : ℝ) - 1))) : 1 / (N : ℝ) + ε ≤ 1 / (Q : ℝ) := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hQN : (Q : ℝ) ≤ (N : ℝ) - 1 := by
    have : (Q : ℝ) + 1 ≤ N := by exact_mod_cast hQ
    linarith
  have h1 : 1 / ((N : ℝ) - 1) ≤ 1 / (Q : ℝ) := one_div_le_one_div_of_le hQpos hQN
  have e : 1 / ((N : ℝ) - 1) = 1 / (N : ℝ) + 1 / ((N : ℝ) * ((N : ℝ) - 1)) := by
    have : (N : ℝ) - 1 ≠ 0 := by linarith
    have : (N : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  linarith

theorem s2_yes {U : Finset ℕ} {sh sh' : ℕ → ℝ} {N D L : ℕ} {ε η η' : ℝ} {a0 : ℤ}
    {S : Finset (ℤ × ℕ)} {cc : ℤ × ℕ → ℕ} (hA : ShAnchor2 U sh sh' N D ε η η' a0)
    (hS : CovSys N D L S cc) (hQ' : ∀ y ∈ S, y.2 + 1 ≤ N)
    (hx : ∃ x : ℤ, ∀ y ∈ S, ¬ x ≡ y.1 [ZMOD (y.2 : ℤ)]) :
    LonelyS (sInst U L D cc S) (sShift U sh' L D cc S) (1 / (N : ℝ) + ε) := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨u, v, huv⟩ : IsCoprime (D : ℤ) (L : ℤ) := Nat.isCoprime_iff_coprime.2 hS.hDL
  have hL := hS.hL
  have hD := hA.hD
  have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  set m : ℤ := u * (x - a0) with hm
  set w : ℤ := -v * (x - a0) with hw
  have hmod : (a0 : ℤ) + D * m = x + L * w := by
    rw [hm, hw]; linear_combination (x - a0) * huv
  refine ⟨((a0 : ℝ) / D + m) / L, fun s hs => ?_⟩
  rcases Finset.mem_union.1 hs with ha | hg
  · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 ha
    rw [sShift_anchor hS hu']
    have e : ((a0 : ℝ) / D + m) / L * ((L * u' : ℕ) : ℝ) + sh' u' =
        ((a0 : ℝ) / D * (u' : ℝ) + sh' u') + ((m * u' : ℤ) : ℝ) := by
      push_cast; field_simp; ring
    rw [e, dist1_add_int]
    exact hA.wit u' hu'
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨n, hn⟩ := sShift_gadget (U := U) (sh := sh') hS hD hy
    rw [hn]
    obtain ⟨hQ2, hQN, hQL⟩ := hS.hQ y hy
    obtain ⟨hc1, hc2, hcop⟩ := hS.hc y hy
    obtain ⟨K, hK⟩ := hQL
    have hK1 : L / y.2 = K := by rw [hK]; exact Nat.mul_div_cancel_left _ (by omega)
    have hLQ : (L : ℝ) = (y.2 : ℝ) * (K : ℝ) := by exact_mod_cast hK
    have hQpos : (0 : ℝ) < (y.2 : ℝ) := by exact_mod_cast (by omega : 0 < y.2)
    have hKpos : (K : ℝ) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hLQ; exact hLR hLQ
    have hQne : (y.2 : ℝ) ≠ 0 := hQpos.ne'
    set Z : ℤ := (a0 : ℤ) + D * m - y.1 with hZ
    have hndvd : ¬ (y.2 : ℤ) ∣ Z := by
      intro hdv
      apply hx y hy
      rw [Int.modEq_iff_dvd]
      have hQL' : (y.2 : ℤ) ∣ (L : ℤ) := ⟨K, by exact_mod_cast hK⟩
      have e : y.1 - x = (L : ℤ) * w - Z := by rw [hZ]; linarith
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_left hQL' w) hdv
    have hndvd' : ¬ (y.2 : ℤ) ∣ (cc y : ℤ) * Z := by
      intro hdv
      have hcp : IsCoprime (y.2 : ℤ) (cc y : ℤ) := Nat.isCoprime_iff_coprime.2 hcop.symm
      exact hndvd (hcp.dvd_of_dvd_mul_left hdv)
    have e : ((a0 : ℝ) / D + m) / L * ((gSpeed D L cc y : ℕ) : ℝ) +
        (-((cc y : ℝ) * (y.1 : ℝ) / (y.2 : ℝ)) + (n : ℝ)) =
        (((cc y : ℤ) * Z : ℤ) : ℝ) / (y.2 : ℝ) + (n : ℝ) := by
      unfold gSpeed
      rw [hK1, hZ]
      push_cast
      rw [hLQ]
      field_simp
      ring
    rw [e, dist1_add_int]
    have h1 := one_div_le_dist1_of_not_dvd ((cc y : ℤ) * Z) y.2 (by omega) hndvd'
    exact (gad_ge hA.hN hQ2 (hQ' y hy) hA.hεN).trans h1

theorem s2_no {U : Finset ℕ} {sh sh' : ℕ → ℝ} {N D L : ℕ} {ε η η' : ℝ} {a0 : ℤ}
    {S : Finset (ℤ × ℕ)} {cc : ℤ × ℕ → ℕ} (hA : ShAnchor2 U sh sh' N D ε η η' a0)
    (hS : CovSys N D L S cc) (hcov : ∀ x : ℤ, ∃ y ∈ S, x ≡ y.1 [ZMOD (y.2 : ℤ)]) :
    ¬ LonelyS (sInst U L D cc S) (sShift U sh' L D cc S) (1 / (N : ℝ) - η) := by
  rintro ⟨t, ht⟩
  have hL := hS.hL
  have hD := hA.hD
  have hη := hA.hη
  have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  have hpin : ∀ u ∈ U, 1 / (N : ℝ) - η' ≤ dist1 (((L : ℝ) * t) * u + sh u) := by
    intro u hu
    have h0 := ht (L * u) (Finset.mem_union_left _ (Finset.mem_image.2 ⟨u, hu, rfl⟩))
    rw [sShift_anchor hS hu, show t * ((L * u : ℕ) : ℝ) = ((L : ℝ) * t) * u by push_cast; ring]
      at h0
    have h1 := dist1_add_le (((L : ℝ) * t) * u + sh u) (sh' u - sh u)
    rw [show ((L : ℝ) * t) * u + sh u + (sh' u - sh u) = ((L : ℝ) * t) * u + sh' u by ring] at h1
    have h2 := hA.lip u hu
    have h3 := hA.hεη
    linarith
  obtain ⟨a, ha⟩ := hA.pin _ hpin
  obtain ⟨y, hy, hcl⟩ := hcov a
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hcl
  have hmem : gSpeed D L cc y ∈ sInst U L D cc S :=
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨y, hy, rfl⟩)
  have hd := ht _ hmem
  obtain ⟨n, hn⟩ := sShift_gadget (U := U) (sh := sh') hS hD hy
  rw [hn] at hd
  obtain ⟨hQ2, hQN, hQL⟩ := hS.hQ y hy
  obtain ⟨hc1, hc2, hcop⟩ := hS.hc y hy
  obtain ⟨K, hK⟩ := hQL
  have hK1 : L / y.2 = K := by rw [hK]; exact Nat.mul_div_cancel_left _ (by omega)
  have hLQ : (L : ℝ) = (y.2 : ℝ) * (K : ℝ) := by exact_mod_cast hK
  have hQpos : (0 : ℝ) < (y.2 : ℝ) := by exact_mod_cast (by omega : 0 < y.2)
  have hQne : (y.2 : ℝ) ≠ 0 := hQpos.ne'
  have hρ : (y.1 : ℝ) = (a : ℝ) + (y.2 : ℝ) * (k : ℝ) := by
    have : (y.1 : ℝ) - a = (y.2 : ℝ) * k := by exact_mod_cast hk
    linarith
  set θ : ℝ := (L : ℝ) * t - (a : ℝ) / D with hθ
  have hval : t * ((gSpeed D L cc y : ℕ) : ℝ) +
      (-((cc y : ℝ) * (y.1 : ℝ) / (y.2 : ℝ)) + (n : ℝ)) =
      ((cc y : ℝ) * D * θ) / (y.2 : ℝ) + ((n - (cc y : ℤ) * k : ℤ) : ℝ) := by
    unfold gSpeed
    rw [hK1, hθ, hρ]
    push_cast
    rw [hLQ]
    have : (K : ℝ) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hLQ; exact hLR hLQ
    field_simp
    ring
  rw [hval, dist1_add_int] at hd
  have hθb : |θ| ≤ η' := ha
  have hc0 : (0 : ℝ) ≤ (cc y : ℝ) := by positivity
  have hD0 : (0 : ℝ) ≤ (D : ℝ) := by positivity
  have hcQ : (cc y : ℝ) < (y.2 : ℝ) := by exact_mod_cast hc2
  have hη'pos : 0 < η' := by have := hA.hεη; have := hA.hε; linarith
  have hz : |(cc y : ℝ) * D * θ / (y.2 : ℝ)| < (D : ℝ) * η' := by
    rw [abs_div, abs_of_pos hQpos, div_lt_iff₀ hQpos, abs_mul, abs_mul, abs_of_nonneg hc0,
      abs_of_nonneg hD0]
    have h1 : (cc y : ℝ) * D * |θ| ≤ (cc y : ℝ) * D * η' :=
      mul_le_mul_of_nonneg_left hθb (mul_nonneg hc0 hD0)
    have hDη : 0 < (D : ℝ) * η' := mul_pos (by exact_mod_cast hD) hη'pos
    have h2 : (cc y : ℝ) * ((D : ℝ) * η') < (y.2 : ℝ) * ((D : ℝ) * η') :=
      mul_lt_mul_of_pos_right hcQ hDη
    nlinarith
  have h3 := dist1_le_abs' ((cc y : ℝ) * D * θ / (y.2 : ℝ))
  have h4 := hA.hηD
  have h5 := hA.hεη
  have h6 := hA.hε
  nlinarith

theorem s2_exact {U : Finset ℕ} {sh sh' : ℕ → ℝ} {N D L : ℕ} {ε η η' : ℝ} {a0 : ℤ}
    {S : Finset (ℤ × ℕ)} {cc : ℤ × ℕ → ℕ} (hA : ShAnchor2 U sh sh' N D ε η η' a0)
    (hS : CovSys N D L S cc)
    (hex : ∀ x : ℝ, ∃ u ∈ U, dist1 (x * u + sh u) ≤ 1 / (N : ℝ)) {δ : ℝ}
    (hδ : 1 / (N : ℝ) + ε < δ) :
    ¬ LonelyS (sInst U L D cc S) (sShift U sh' L D cc S) δ := by
  refine not_lonelyS_of_cover (fun t => ?_) hδ
  obtain ⟨u, hu, hd⟩ := hex ((L : ℝ) * t)
  refine ⟨L * u, Finset.mem_union_left _ (Finset.mem_image.2 ⟨u, hu, rfl⟩), ?_⟩
  rw [sShift_anchor hS hu, show t * ((L * u : ℕ) : ℝ) = ((L : ℝ) * t) * u by push_cast; ring]
  have h1 := dist1_add_le (((L : ℝ) * t) * u + sh u) (sh' u - sh u)
  rw [show ((L : ℝ) * t) * u + sh u + (sh' u - sh u) = ((L : ℝ) * t) * u + sh' u by ring] at h1
  have h2 := hA.lip u hu
  linarith

/-- **The exact two-sided value:** `1/N + ε` in the yes case. -/
theorem s2_isMLS {U : Finset ℕ} {sh sh' : ℕ → ℝ} {N D L : ℕ} {ε η η' : ℝ} {a0 : ℤ}
    {S : Finset (ℤ × ℕ)} {cc : ℤ × ℕ → ℕ} (hA : ShAnchor2 U sh sh' N D ε η η' a0)
    (hS : CovSys N D L S cc) (hQ' : ∀ y ∈ S, y.2 + 1 ≤ N)
    (hx : ∃ x : ℤ, ∀ y ∈ S, ¬ x ≡ y.1 [ZMOD (y.2 : ℤ)])
    (hex : ∀ x : ℝ, ∃ u ∈ U, dist1 (x * u + sh u) ≤ 1 / (N : ℝ)) :
    IsMLS (sInst U L D cc S) (sShift U sh' L D cc S) (1 / (N : ℝ) + ε) :=
  ⟨s2_yes hA hS hQ' hx, fun _ hδ => s2_exact hA hS hex hδ⟩

/-- Lemma L feeds Theorem S+-: the perturbed anchor built by `liftSh` satisfies `ShAnchor2`. -/
theorem shAnchor2_of_lift {U : Finset ℕ} {sh : ℕ → ℝ} {N D : ℕ} {η' : ℝ} {a0 : ℤ}
    (hA : ShAnchor U sh N D η' a0) (hN3 : 3 ≤ N) {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η)
    (hεη : ε + η ≤ η') (hεN : ε ≤ 1 / ((N : ℝ) * ((N : ℝ) - 1)))
    (hε2 : 1 / (N : ℝ) + 2 * ε ≤ 1 / 2) :
    ShAnchor2 U sh (liftSh sh ((a0 : ℝ) / D) (1 / (N : ℝ)) ε) N D ε η η' a0 :=
  ⟨hN3, hA.hD, hε, hη, hεη, hA.hηD, hεN, lift_wit hε hε2 hA.wit,
    fun u _ => lift_lip sh _ _ ε hε u, hA.pin⟩

end ShiftedHardness

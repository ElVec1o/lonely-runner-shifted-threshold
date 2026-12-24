import LRSpectrumFull.ShiftedHardness.ShiftPol

/-!
# Theorem S*: a shifted anchor plus a system of incongruence classes

Written and checked with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  A continuous-integration build of this file is pending (see the repository README).

This file does not mention Poliakova's configuration.  It takes an *anchor* `(U, sh)` given only by

* `wit`: a time `a0/D` at which every runner is at distance `≥ 1/N`;
* `pin`: if every runner is at distance `≥ 1/N - η` at `x`, then `x` is within `η` of `(1/D) ℤ`;
* `(D+1) η ≤ 1/N`, `η > 0`.

A system `S` of classes `(ρ, Q)` with multipliers `cc y` (`CovSys`) gives the instance
`sInst` = speeds `L u` (shift `sh u`) together with gadget speeds `D * cc y * (L / Q)` and shift
`-(cc y) ρ / Q` (modulo integers).  Results:

* `shS_yes`: some integer avoids all classes => `LonelyS (1/N)`;
* `shS_no`: the classes cover `ℤ` => not `LonelyS (1/N - η)`;
* `shS_exact`: if every time has an anchor runner within `1/N`, nothing above `1/N` is lonely;
* `shS_isMLS`: the exact value `1/N` in the yes case; `shS_card`: `|V| = |U| + |gadget speeds|`.

The statements assume exactly the fields of `ShAnchor` and `CovSys`.  Nothing here is a complexity
statement.
-/

open Finset LonelyNP

namespace ShiftedHardness

/-- Anchor data: witness `a0/D`, pinning radius `η`, and `(D+1) η ≤ 1/N`. -/
structure ShAnchor (U : Finset ℕ) (sh : ℕ → ℝ) (N D : ℕ) (η : ℝ) (a0 : ℤ) : Prop where
  hN : 2 ≤ N
  hD : 1 ≤ D
  hη : 0 < η
  hηD : ((D : ℝ) + 1) * η ≤ 1 / (N : ℝ)
  wit : ∀ u ∈ U, 1 / (N : ℝ) ≤ dist1 ((a0 : ℝ) / D * (u : ℝ) + sh u)
  pin : ∀ x : ℝ, (∀ u ∈ U, 1 / (N : ℝ) - η ≤ dist1 (x * u + sh u)) →
    ∃ a : ℤ, |x - (a : ℝ) / D| ≤ η

/-- A system of classes `x ≡ ρ (mod Q)` with multipliers `cc`. -/
structure CovSys (N D L : ℕ) (S : Finset (ℤ × ℕ)) (cc : ℤ × ℕ → ℕ) : Prop where
  hL : 0 < L
  hDL : Nat.Coprime D L
  hQ : ∀ y ∈ S, 2 ≤ y.2 ∧ y.2 ≤ N ∧ y.2 ∣ L
  hc : ∀ y ∈ S, 1 ≤ cc y ∧ cc y < y.2 ∧ Nat.Coprime (cc y) y.2
  hcons : ∀ y ∈ S, ∀ y' ∈ S, y.2 = y'.2 → cc y = cc y' → y.1 ≡ y'.1 [ZMOD (y.2 : ℤ)]

/-! ### The instance -/

/-- The gadget speed of a class. -/
def gSpeed (D L : ℕ) (cc : ℤ × ℕ → ℕ) (y : ℤ × ℕ) : ℕ := D * cc y * (L / y.2)

def gSpeeds (D L : ℕ) (cc : ℤ × ℕ → ℕ) (S : Finset (ℤ × ℕ)) : Finset ℕ := S.image (gSpeed D L cc)

def aSpeeds (U : Finset ℕ) (L : ℕ) : Finset ℕ := U.image (fun u => L * u)

/-- The speed set of the instance. -/
def sInst (U : Finset ℕ) (L D : ℕ) (cc : ℤ × ℕ → ℕ) (S : Finset (ℤ × ℕ)) : Finset ℕ :=
  aSpeeds U L ∪ gSpeeds D L cc S

open Classical in
/-- The shift of a gadget speed: `-(c ρ / Q)` for a class with that speed (any, by well-definedness
modulo `ℤ`; see `gShift_val`). -/
noncomputable def gShift (D L : ℕ) (cc : ℤ × ℕ → ℕ) (S : Finset (ℤ × ℕ)) (v : ℕ) : ℝ :=
  if h : ∃ y, y ∈ S ∧ gSpeed D L cc y = v then
    -((cc (Classical.choose h) : ℝ) * ((Classical.choose h).1 : ℝ) / ((Classical.choose h).2 : ℝ))
  else 0

/-- The shift function of the instance. -/
noncomputable def sShift (U : Finset ℕ) (sh : ℕ → ℝ) (L D : ℕ) (cc : ℤ × ℕ → ℕ)
    (S : Finset (ℤ × ℕ)) (v : ℕ) : ℝ :=
  if v ∈ aSpeeds U L then sh (v / L) else gShift D L cc S v

/-! ### Distinct classes give distinct speeds -/

lemma gSpeed_inj {N D L : ℕ} {S : Finset (ℤ × ℕ)} {cc : ℤ × ℕ → ℕ} (hS : CovSys N D L S cc)
    (hD : 1 ≤ D) {y y' : ℤ × ℕ} (hy : y ∈ S) (hy' : y' ∈ S)
    (h : gSpeed D L cc y = gSpeed D L cc y') : y.2 = y'.2 ∧ cc y = cc y' := by
  obtain ⟨hQ2, -, ⟨K, hK⟩⟩ := hS.hQ y hy
  obtain ⟨hQ2', -, ⟨K', hK'⟩⟩ := hS.hQ y' hy'
  obtain ⟨hc1, hc2, hcop⟩ := hS.hc y hy
  obtain ⟨hc1', hc2', hcop'⟩ := hS.hc y' hy'
  have hL := hS.hL
  have hK1 : L / y.2 = K := by rw [hK]; exact Nat.mul_div_cancel_left _ (by omega)
  have hK1' : L / y'.2 = K' := by rw [hK']; exact Nat.mul_div_cancel_left _ (by omega)
  unfold gSpeed at h
  rw [hK1, hK1'] at h
  have h2 : cc y * K = cc y' * K' := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < D by omega)
    rw [← mul_assoc, ← mul_assoc]; exact h
  have h3 : L * (cc y * y'.2) = L * (cc y' * y.2) := by
    calc L * (cc y * y'.2) = (y.2 * K) * (cc y * y'.2) := by rw [← hK]
      _ = (cc y * K) * (y.2 * y'.2) := by ring
      _ = (cc y' * K') * (y.2 * y'.2) := by rw [h2]
      _ = (y'.2 * K') * (cc y' * y.2) := by ring
      _ = L * (cc y' * y.2) := by rw [← hK']
  have h4 : cc y * y'.2 = cc y' * y.2 := Nat.eq_of_mul_eq_mul_left hL h3
  have d1 : y.2 ∣ y'.2 :=
    (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left (⟨cc y', by rw [h4]; ring⟩ : y.2 ∣ cc y * y'.2)
  have d2 : y'.2 ∣ y.2 :=
    (Nat.Coprime.symm hcop').dvd_of_dvd_mul_left (⟨cc y, by rw [← h4]; ring⟩ : y'.2 ∣ cc y' * y.2)
  have hQQ : y.2 = y'.2 := Nat.dvd_antisymm d1 d2
  refine ⟨hQQ, ?_⟩
  rw [← hQQ] at h4
  exact Nat.eq_of_mul_eq_mul_right (by omega) h4

/-- A gadget speed is never an anchor speed `L u`. -/
lemma gSpeed_ne_anchor {N D L : ℕ} {S : Finset (ℤ × ℕ)} {cc : ℤ × ℕ → ℕ}
    (hS : CovSys N D L S cc) {y : ℤ × ℕ} (hy : y ∈ S) (u : ℕ) : L * u ≠ gSpeed D L cc y := by
  intro h
  obtain ⟨hQ2, -, hQL⟩ := hS.hQ y hy
  obtain ⟨hc1, hc2, hcop⟩ := hS.hc y hy
  obtain ⟨K, hK⟩ := hQL
  have hL := hS.hL
  have hKpos : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; simp at hK; omega)
  have hK1 : L / y.2 = K := by rw [hK]; exact Nat.mul_div_cancel_left _ (by omega)
  unfold gSpeed at h
  rw [hK1] at h
  have h2 : (y.2 * u) * K = (D * cc y) * K := by
    calc (y.2 * u) * K = (y.2 * K) * u := by ring
      _ = L * u := by rw [← hK]
      _ = D * cc y * K := h
  have h3 : y.2 * u = D * cc y := Nat.eq_of_mul_eq_mul_right hKpos h2
  have hQL' : y.2 ∣ L := ⟨K, hK⟩
  have hDQ : Nat.Coprime D y.2 := Nat.Coprime.coprime_dvd_right hQL' hS.hDL
  have hdvd : y.2 ∣ D * cc y := ⟨u, h3.symm⟩
  have hdc : y.2 ∣ cc y := (Nat.Coprime.symm hDQ).dvd_of_dvd_mul_left hdvd
  have := Nat.le_of_dvd (by omega) hdc
  omega

/-! ### Shifts -/

lemma gShift_val {N D L : ℕ} {S : Finset (ℤ × ℕ)} {cc : ℤ × ℕ → ℕ} (hS : CovSys N D L S cc)
    (hD : 1 ≤ D) {y : ℤ × ℕ} (hy : y ∈ S) :
    ∃ n : ℤ, gShift D L cc S (gSpeed D L cc y) =
      -((cc y : ℝ) * (y.1 : ℝ) / (y.2 : ℝ)) + (n : ℝ) := by
  have h : ∃ y', y' ∈ S ∧ gSpeed D L cc y' = gSpeed D L cc y := ⟨y, hy, rfl⟩
  unfold gShift
  rw [dif_pos h]
  have hspec := Classical.choose_spec h
  generalize Classical.choose h = y' at hspec ⊢
  obtain ⟨hy'S, hy'e⟩ := hspec
  obtain ⟨hq, hcc⟩ := gSpeed_inj hS hD hy'S hy hy'e
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 (hS.hcons y' hy'S y hy hq hcc)
  refine ⟨(cc y : ℤ) * k, ?_⟩
  rw [hcc, hq]
  rw [hq] at hk
  have hQpos : (0 : ℝ) < (y.2 : ℝ) := by
    have := (hS.hQ y hy).1
    exact_mod_cast (by omega : 0 < y.2)
  have hkR : (y.1 : ℝ) - (y'.1 : ℝ) = (y.2 : ℝ) * (k : ℝ) := by exact_mod_cast hk
  have hρ : (y'.1 : ℝ) = (y.1 : ℝ) - (y.2 : ℝ) * (k : ℝ) := by linarith
  rw [hρ]
  push_cast
  field_simp
  ring

lemma sShift_anchor {N D L : ℕ} {S : Finset (ℤ × ℕ)} {cc : ℤ × ℕ → ℕ} {U : Finset ℕ}
    {sh : ℕ → ℝ} (hS : CovSys N D L S cc) {u : ℕ} (hu : u ∈ U) :
    sShift U sh L D cc S (L * u) = sh u := by
  unfold sShift
  have hmem : L * u ∈ aSpeeds U L := Finset.mem_image.2 ⟨u, hu, rfl⟩
  rw [if_pos hmem, Nat.mul_div_cancel_left u hS.hL]

lemma sShift_gadget {N D L : ℕ} {S : Finset (ℤ × ℕ)} {cc : ℤ × ℕ → ℕ} {U : Finset ℕ}
    {sh : ℕ → ℝ} (hS : CovSys N D L S cc) (hD : 1 ≤ D) {y : ℤ × ℕ} (hy : y ∈ S) :
    ∃ n : ℤ, sShift U sh L D cc S (gSpeed D L cc y) =
      -((cc y : ℝ) * (y.1 : ℝ) / (y.2 : ℝ)) + (n : ℝ) := by
  unfold sShift
  rw [if_neg]
  · exact gShift_val hS hD hy
  · intro hmem
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 hmem
    exact gSpeed_ne_anchor hS hy u hu

lemma dist1_le_abs' (z : ℝ) : dist1 z ≤ |z| := by
  simpa using dist1_le_sub z 0

/-! ### Theorem S* -/

/-- **(yes)** If some integer avoids every class, the instance is `1/N`-lonely. -/
theorem shS_yes {U : Finset ℕ} {sh : ℕ → ℝ} {N D L : ℕ} {η : ℝ} {a0 : ℤ}
    {S : Finset (ℤ × ℕ)} {cc : ℤ × ℕ → ℕ} (hA : ShAnchor U sh N D η a0)
    (hS : CovSys N D L S cc) (hx : ∃ x : ℤ, ∀ y ∈ S, ¬ x ≡ y.1 [ZMOD (y.2 : ℤ)]) :
    LonelyS (sInst U L D cc S) (sShift U sh L D cc S) (1 / (N : ℝ)) := by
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
    have e : ((a0 : ℝ) / D + m) / L * ((L * u' : ℕ) : ℝ) + sh u' =
        ((a0 : ℝ) / D * (u' : ℝ) + sh u') + ((m * u' : ℤ) : ℝ) := by
      push_cast; field_simp; ring
    rw [e, dist1_add_int]
    exact hA.wit u' hu'
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨n, hn⟩ := sShift_gadget (U := U) (sh := sh) hS hD hy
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
    have h2 : 1 / (N : ℝ) ≤ 1 / (y.2 : ℝ) :=
      one_div_le_one_div_of_le hQpos (by exact_mod_cast hQN)
    exact h2.trans h1

/-- **(no)** If the classes cover `ℤ`, no time is `(1/N - η)`-lonely. -/
theorem shS_no {U : Finset ℕ} {sh : ℕ → ℝ} {N D L : ℕ} {η : ℝ} {a0 : ℤ}
    {S : Finset (ℤ × ℕ)} {cc : ℤ × ℕ → ℕ} (hA : ShAnchor U sh N D η a0)
    (hS : CovSys N D L S cc) (hcov : ∀ x : ℤ, ∃ y ∈ S, x ≡ y.1 [ZMOD (y.2 : ℤ)]) :
    ¬ LonelyS (sInst U L D cc S) (sShift U sh L D cc S) (1 / (N : ℝ) - η) := by
  rintro ⟨t, ht⟩
  have hL := hS.hL
  have hD := hA.hD
  have hη := hA.hη
  have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  have hpin : ∀ u ∈ U, 1 / (N : ℝ) - η ≤ dist1 (((L : ℝ) * t) * u + sh u) := by
    intro u hu
    have := ht (L * u) (Finset.mem_union_left _ (Finset.mem_image.2 ⟨u, hu, rfl⟩))
    rw [sShift_anchor hS hu, show t * ((L * u : ℕ) : ℝ) = ((L : ℝ) * t) * u by push_cast; ring]
      at this
    exact this
  obtain ⟨a, ha⟩ := hA.pin _ hpin
  obtain ⟨y, hy, hcl⟩ := hcov a
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hcl
  have hmem : gSpeed D L cc y ∈ sInst U L D cc S :=
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨y, hy, rfl⟩)
  have hd := ht _ hmem
  obtain ⟨n, hn⟩ := sShift_gadget (U := U) (sh := sh) hS hD hy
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
  have hθb : |θ| ≤ η := ha
  have hc0 : (0 : ℝ) ≤ (cc y : ℝ) := by positivity
  have hD0 : (0 : ℝ) ≤ (D : ℝ) := by positivity
  have hcQ : (cc y : ℝ) < (y.2 : ℝ) := by exact_mod_cast hc2
  have hz : |(cc y : ℝ) * D * θ / (y.2 : ℝ)| < (D : ℝ) * η := by
    rw [abs_div, abs_of_pos hQpos, div_lt_iff₀ hQpos, abs_mul, abs_mul, abs_of_nonneg hc0,
      abs_of_nonneg hD0]
    have h1 : (cc y : ℝ) * D * |θ| ≤ (cc y : ℝ) * D * η := by
      exact mul_le_mul_of_nonneg_left hθb (mul_nonneg hc0 hD0)
    have hDη : 0 < (D : ℝ) * η := mul_pos (by exact_mod_cast hD) hη
    have h2 : (cc y : ℝ) * ((D : ℝ) * η) < (y.2 : ℝ) * ((D : ℝ) * η) :=
      mul_lt_mul_of_pos_right hcQ hDη
    nlinarith
  have h3 := dist1_le_abs' ((cc y : ℝ) * D * θ / (y.2 : ℝ))
  have h4 := hA.hηD
  linarith

/-- **(exact)** If every time has an anchor runner within `1/N`, nothing above `1/N` is lonely. -/
theorem shS_exact {U : Finset ℕ} {sh : ℕ → ℝ} {N D L : ℕ} {S : Finset (ℤ × ℕ)}
    {cc : ℤ × ℕ → ℕ} (hS : CovSys N D L S cc)
    (hex : ∀ x : ℝ, ∃ u ∈ U, dist1 (x * u + sh u) ≤ 1 / (N : ℝ)) {δ : ℝ} (hδ : 1 / (N : ℝ) < δ) :
    ¬ LonelyS (sInst U L D cc S) (sShift U sh L D cc S) δ := by
  refine not_lonelyS_of_cover (fun t => ?_) hδ
  obtain ⟨u, hu, hd⟩ := hex ((L : ℝ) * t)
  refine ⟨L * u, Finset.mem_union_left _ (Finset.mem_image.2 ⟨u, hu, rfl⟩), ?_⟩
  rw [sShift_anchor hS hu, show t * ((L * u : ℕ) : ℝ) = ((L : ℝ) * t) * u by push_cast; ring]
  exact hd

/-- The exact value in the yes case. -/
theorem shS_isMLS {U : Finset ℕ} {sh : ℕ → ℝ} {N D L : ℕ} {η : ℝ} {a0 : ℤ}
    {S : Finset (ℤ × ℕ)} {cc : ℤ × ℕ → ℕ} (hA : ShAnchor U sh N D η a0)
    (hS : CovSys N D L S cc) (hx : ∃ x : ℤ, ∀ y ∈ S, ¬ x ≡ y.1 [ZMOD (y.2 : ℤ)])
    (hex : ∀ x : ℝ, ∃ u ∈ U, dist1 (x * u + sh u) ≤ 1 / (N : ℝ)) :
    IsMLS (sInst U L D cc S) (sShift U sh L D cc S) (1 / (N : ℝ)) :=
  ⟨shS_yes hA hS hx, fun _ hδ => shS_exact hS hex hδ⟩

/-! ### Cardinality and positivity -/

lemma card_gSpeeds {N D L : ℕ} {S : Finset (ℤ × ℕ)} {cc : ℤ × ℕ → ℕ} (hS : CovSys N D L S cc)
    (hD : 1 ≤ D) :
    (gSpeeds D L cc S).card = (S.image (fun y => (y.2, cc y))).card := by
  have e : gSpeeds D L cc S =
      (S.image (fun y => (y.2, cc y))).image (fun k => D * k.2 * (L / k.1)) := by
    rw [Finset.image_image]; rfl
  rw [e]
  apply Finset.card_image_of_injOn
  intro k hk k' hk' h
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hk)
  obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hk')
  have h' : gSpeed D L cc y = gSpeed D L cc y' := h
  have := gSpeed_inj hS hD hy hy' h'
  exact Prod.ext this.1 this.2

/-- `|V| = |U| + (number of gadget speeds)`. -/
theorem shS_card {U : Finset ℕ} {N D L : ℕ} {S : Finset (ℤ × ℕ)} {cc : ℤ × ℕ → ℕ}
    (hS : CovSys N D L S cc) :
    (sInst U L D cc S).card = U.card + (gSpeeds D L cc S).card := by
  have hd : Disjoint (aSpeeds U L) (gSpeeds D L cc S) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨y, hy, hyv⟩ := Finset.mem_image.1 hv'
    exact gSpeed_ne_anchor hS hy u hyv.symm
  unfold sInst
  rw [Finset.card_union_eq_card_add_card.2 hd]
  congr 1
  unfold aSpeeds
  exact Finset.card_image_of_injective U (fun a b h => Nat.eq_of_mul_eq_mul_left hS.hL h)

/-- All speeds of the instance are positive when those of the anchor are. -/
theorem sInst_pos {U : Finset ℕ} {N D L : ℕ} {S : Finset (ℤ × ℕ)} {cc : ℤ × ℕ → ℕ}
    (hS : CovSys N D L S cc) (hD : 1 ≤ D) (hU : ∀ u ∈ U, 0 < u) :
    ∀ v ∈ sInst U L D cc S, 0 < v := by
  intro v hv
  rcases Finset.mem_union.1 hv with ha | hg
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
    exact Nat.mul_pos hS.hL (hU u hu)
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨hQ2, -, hQL⟩ := hS.hQ y hy
    obtain ⟨hc1, -, -⟩ := hS.hc y hy
    have : 0 < L / y.2 := Nat.div_pos (Nat.le_of_dvd hS.hL hQL) (by omega)
    unfold gSpeed
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) this

end ShiftedHardness

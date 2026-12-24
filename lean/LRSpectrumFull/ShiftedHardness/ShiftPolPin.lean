import LRSpectrumFull.ShiftedHardness.ShiftPol

/-!
# Robust strict locality and pinning for Poliakova's configuration

Written and checked with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  A continuous-integration build of this file is pending (see the repository README).

* `core` : the scale-free nine-case analysis (Poliakova's Section 3 case analysis, with a margin
  `g`): if `c ∈ C9`, `round (c u)` is odd and `dist1 (c u) ≤ δ - 2g` (`0 ≤ g`, `5g ≤ δ`), then one of
  the eight runners of the rule at the scale of `u` is within `δ - g` of `ℤ`.
* `pol_robust` (R2): if every runner of `polU M B` is at distance `≥ 1/M - η` at time `x`
  (`0 ≤ η`, `5η < 1/M`), then every base speed `2j`, `1 ≤ j ≤ M-1`, is at distance `≥ 1/M - 2η`.
  With `η = 0` this is the strict form of Poliakova's locality (THEORY_2, Theorem G).
* `pol_pin` (R3): if moreover `0 < η` and `2η < 1/(M(M+1))`, then `|x - a/(2M)| ≤ η` for some
  integer `a` (via the built `LonelyNPRegime.clock_lemma`).

The margin condition here is `5η < 1/M` (the form `η ≤ 1/(8M)` implies it).
-/

open Finset LonelyNP

namespace ShiftedHardness

/-- One of the eight runners of the rule at scale-variable `u` is within `ε`. -/
def RuleNear (δ u ε : ℝ) : Prop :=
  dist1 (12 * u + (1 + δ) / 2) ≤ ε ∨ dist1 (24 * u + (1 + δ) / 2) ≤ ε ∨
  dist1 (48 * u + (1 + δ) / 2) ≤ ε ∨ dist1 (96 * u + (1 + δ) / 2) ≤ ε ∨
  dist1 (16 * u + -δ) ≤ ε ∨ dist1 (64 * u + -δ) ≤ ε ∨
  dist1 (3 * u + 1 / 4) ≤ ε ∨ dist1 (9 * u + 1 / 4) ≤ ε

/-- If `round y` were even, `y/2` would be at least as close to `ℤ` as `y`. -/
lemma odd_round (y : ℝ) (h : dist1 y < dist1 (y / 2)) : Odd (round y) := by
  rcases Int.even_or_odd (round y) with ⟨m, hm⟩ | hodd
  · exfalso
    have h1 : dist1 (y / 2) ≤ |y / 2 - (m : ℝ)| := dist1_le_sub _ m
    have h2 : |y / 2 - (m : ℝ)| = dist1 y / 2 := by
      have e : y / 2 - (m : ℝ) = (y - round y) / 2 := by
        rw [hm]; push_cast; ring
      rw [e, abs_div, abs_two]
      rfl
    have h3 := dist1_nonneg y
    linarith
  · exact hodd

/-- **The nine-case analysis** (Poliakova, with a margin). -/
theorem core (δ g u : ℝ) (c : ℕ) (hc : c ∈ C9) (hg : 0 ≤ g) (h5 : 5 * g ≤ δ)
    (hodd : Odd (round ((c : ℝ) * u))) (hw : dist1 ((c : ℝ) * u) ≤ δ - 2 * g) :
    RuleNear δ u (δ - g) := by
  obtain ⟨j, hj⟩ := hodd
  have hcu : (c : ℝ) * u = 2 * (j : ℝ) + 1 + ((c : ℝ) * u - round ((c : ℝ) * u)) := by
    rw [hj]; push_cast; ring
  have hwabs : |(c : ℝ) * u - round ((c : ℝ) * u)| ≤ δ - 2 * g := hw
  generalize ((c : ℝ) * u - round ((c : ℝ) * u)) = w at hcu hwabs
  rw [abs_le] at hwabs
  obtain ⟨hwl, hwr⟩ := hwabs
  simp only [C9, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> push_cast at hcu
  · -- c = 8 : runners 12 (shift (1+δ)/2) and 16 (shift -δ)
    by_cases h3 : w ≤ (δ - 2 * g) / 3
    · exact Or.inl (dist1_le_of _ (3 * j + 2) _ (by push_cast; linarith) (by push_cast; linarith))
    · have h3' := not_le.mp h3
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (dist1_le_of _ (4 * j + 2) _ (by push_cast; linarith) (by push_cast; linarith))))))
  · -- c = 12 : runners 3 and 9 (shift 1/4)
    rcases Int.even_or_odd j with ⟨i, hi⟩ | ⟨i, hi⟩
    · have hi' : (j : ℝ) = i + i := by exact_mod_cast hi
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (dist1_le_of _ (3 * i + 1) _ (by push_cast; linarith) (by push_cast; linarith))))))))
    · have hi' : (j : ℝ) = 2 * i + 1 := by exact_mod_cast hi
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (dist1_le_of _ (i + 1) _ (by push_cast; linarith) (by push_cast; linarith))))))))
  · -- c = 16 : runners 24 (shift (1+δ)/2) and 16 (shift -δ)
    by_cases h3 : w ≤ (δ - 2 * g) / 3
    · exact Or.inr (Or.inl
        (dist1_le_of _ (3 * j + 2) _ (by push_cast; linarith) (by push_cast; linarith)))
    · have h3' := not_le.mp h3
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (dist1_le_of _ (2 * j + 1) _ (by push_cast; linarith) (by push_cast; linarith))))))
  · -- c = 24 : runner 12 (shift (1+δ)/2)
    exact Or.inl (dist1_le_of _ (j + 1) _ (by push_cast; linarith) (by push_cast; linarith))
  · -- c = 32 : runners 48 (shift (1+δ)/2) and 64 (shift -δ)
    by_cases h3 : w ≤ (δ - 2 * g) / 3
    · exact Or.inr (Or.inr (Or.inl
        (dist1_le_of _ (3 * j + 2) _ (by push_cast; linarith) (by push_cast; linarith))))
    · have h3' := not_le.mp h3
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (dist1_le_of _ (4 * j + 2) _ (by push_cast; linarith) (by push_cast; linarith)))))))
  · -- c = 48 : runner 24 (shift (1+δ)/2)
    exact Or.inr (Or.inl
      (dist1_le_of _ (j + 1) _ (by push_cast; linarith) (by push_cast; linarith)))
  · -- c = 64 : runners 96 (shift (1+δ)/2) and 64 (shift -δ)
    by_cases h3 : w ≤ (δ - 2 * g) / 3
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (dist1_le_of _ (3 * j + 2) _ (by push_cast; linarith) (by push_cast; linarith)))))
    · have h3' := not_le.mp h3
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (dist1_le_of _ (2 * j + 1) _ (by push_cast; linarith) (by push_cast; linarith)))))))
  · -- c = 96 : runner 48 (shift (1+δ)/2)
    exact Or.inr (Or.inr (Or.inl
      (dist1_le_of _ (j + 1) _ (by push_cast; linarith) (by push_cast; linarith))))
  · -- c = 192 : runner 96 (shift (1+δ)/2)
    exact Or.inr (Or.inr (Or.inr (Or.inl
      (dist1_le_of _ (j + 1) _ (by push_cast; linarith) (by push_cast; linarith)))))

/-- From `RuleNear` at `u = b x` to an actual runner of the configuration. -/
lemma near_runner {M : ℕ} {B : Finset ℕ} (hB : Adm M B) {b : ℕ} (hb : b ∈ B) (x ε : ℝ)
    (h : RuleNear (1 / (M : ℝ)) ((b : ℝ) * x) ε) :
    ∃ v ∈ polU M B, dist1 (x * v + polSh M B v) ≤ ε := by
  rcases h with h | h | h | h | h | h | h | h
  · refine ⟨12 * b, mem_polU_RA (by decide) hb, ?_⟩
    rw [polSh_RA (c := 12) (by decide) hb, show x * ((12 * b : ℕ) : ℝ) = 12 * ((b : ℝ) * x) by push_cast; ring]
    exact h
  · refine ⟨24 * b, mem_polU_RA (by decide) hb, ?_⟩
    rw [polSh_RA (c := 24) (by decide) hb, show x * ((24 * b : ℕ) : ℝ) = 24 * ((b : ℝ) * x) by push_cast; ring]
    exact h
  · refine ⟨48 * b, mem_polU_RA (by decide) hb, ?_⟩
    rw [polSh_RA (c := 48) (by decide) hb, show x * ((48 * b : ℕ) : ℝ) = 48 * ((b : ℝ) * x) by push_cast; ring]
    exact h
  · refine ⟨96 * b, mem_polU_RA (by decide) hb, ?_⟩
    rw [polSh_RA (c := 96) (by decide) hb, show x * ((96 * b : ℕ) : ℝ) = 96 * ((b : ℝ) * x) by push_cast; ring]
    exact h
  · refine ⟨16 * b, mem_polU_RB (by decide) hb, ?_⟩
    rw [polSh_RB hB (c := 16) (by decide) hb,
      show x * ((16 * b : ℕ) : ℝ) = 16 * ((b : ℝ) * x) by push_cast; ring]
    exact h
  · refine ⟨64 * b, mem_polU_RB (by decide) hb, ?_⟩
    rw [polSh_RB hB (c := 64) (by decide) hb,
      show x * ((64 * b : ℕ) : ℝ) = 64 * ((b : ℝ) * x) by push_cast; ring]
    exact h
  · refine ⟨3 * b, mem_polU_RC (by decide) hb, ?_⟩
    rw [polSh_RC hB (c := 3) (by decide) hb, show x * ((3 * b : ℕ) : ℝ) = 3 * ((b : ℝ) * x) by push_cast; ring]
    exact h
  · refine ⟨9 * b, mem_polU_RC (by decide) hb, ?_⟩
    rw [polSh_RC hB (c := 9) (by decide) hb, show x * ((9 * b : ℕ) : ℝ) = 9 * ((b : ℝ) * x) by push_cast; ring]
    exact h

/-- A touched base speed `2 j0 = c b` has a smaller base speed `2 j'` with `2 j' x = (c b x)/2`. -/
lemma affected_split {B : Finset ℕ} (j0 : ℕ) (h1 : 1 ≤ j0) (hA : 2 * j0 ∈ imgs C9 B) (x : ℝ) :
    ∃ b ∈ B, ∃ c ∈ C9, ∃ j' : ℕ, 1 ≤ j' ∧ j' < j0 ∧
      (c : ℝ) * ((b : ℝ) * x) = (j0 : ℝ) * (2 * x) ∧
      (c : ℝ) * ((b : ℝ) * x) / 2 = (j' : ℝ) * (2 * x) := by
  obtain ⟨c, hc, b, hb, hcb⟩ := mem_imgs.1 hA
  have h4 : 4 ∣ c := by
    simp only [C9, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | norm_num
  obtain ⟨d, rfl⟩ := h4
  have hj : j0 = 2 * (d * b) := by
    have e : 4 * d * b = 4 * (d * b) := by ring
    omega
  refine ⟨b, hb, 4 * d, hc, d * b, by omega, by omega, ?_, ?_⟩
  · have hj' : (j0 : ℝ) = 2 * ((d : ℝ) * b) := by exact_mod_cast hj
    rw [hj']; push_cast; ring
  · push_cast; ring

/-- The minimal-counterexample step shared by `pol_robust` and the cover theorem. -/
lemma robust_aux {M : ℕ} {B : Finset ℕ} (hB : Adm M B) {η x : ℝ} (hη : 0 ≤ η)
    (h5 : 5 * η < 1 / (M : ℝ))
    (hex : ∃ j, 1 ≤ j ∧ j ≤ M - 1 ∧ dist1 ((j : ℝ) * (2 * x)) < 1 / (M : ℝ) - 2 * η) :
    ∃ v ∈ polU M B, dist1 (x * v + polSh M B v) < 1 / (M : ℝ) - η := by
  classical
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  have hmin : ∀ i, i < Nat.find hex →
      ¬ (1 ≤ i ∧ i ≤ M - 1 ∧ dist1 ((i : ℝ) * (2 * x)) < 1 / (M : ℝ) - 2 * η) :=
    fun i hi => Nat.find_min hex hi
  set j0 := Nat.find hex with hj0
  by_cases hA : 2 * j0 ∈ imgs C9 B
  · obtain ⟨b, hb, c, hc, j', hj'1, hj'lt, hx1, hx2⟩ := affected_split j0 h1 hA x
    have hfar : 1 / (M : ℝ) - 2 * η ≤ dist1 ((j' : ℝ) * (2 * x)) := by
      by_contra hcon
      exact hmin j' hj'lt ⟨hj'1, by omega, not_le.mp hcon⟩
    have hyd : dist1 ((c : ℝ) * ((b : ℝ) * x)) < 1 / (M : ℝ) - 2 * η := by rw [hx1]; exact h3
    have hodd : Odd (round ((c : ℝ) * ((b : ℝ) * x))) :=
      odd_round _ (by rw [hx2]; linarith)
    have hd0 := dist1_nonneg ((c : ℝ) * ((b : ℝ) * x))
    obtain ⟨g2, hg2⟩ : ∃ g2 : ℝ,
        g2 = min ((1 / (M : ℝ) - dist1 ((c : ℝ) * ((b : ℝ) * x))) / 2) ((1 / (M : ℝ)) / 5) :=
      ⟨_, rfl⟩
    have hg2a : g2 ≤ (1 / (M : ℝ) - dist1 ((c : ℝ) * ((b : ℝ) * x))) / 2 := by
      rw [hg2]; exact min_le_left _ _
    have hg2b : g2 ≤ (1 / (M : ℝ)) / 5 := by rw [hg2]; exact min_le_right _ _
    have hgg : η < g2 := by rw [hg2]; exact lt_min (by linarith) (by linarith)
    have hnear := core (1 / (M : ℝ)) g2 ((b : ℝ) * x) c hc (by linarith) (by linarith) hodd
      (by linarith)
    obtain ⟨v, hv, hd⟩ := near_runner hB hb x _ hnear
    exact ⟨v, hv, by linarith⟩
  · refine ⟨2 * j0, mem_polU_base h1 h2 hA, ?_⟩
    rw [polSh_base hB hA,
      show x * ((2 * j0 : ℕ) : ℝ) + 0 = (j0 : ℝ) * (2 * x) by push_cast; ring]
    linarith

/-- **R2: robust strict locality.** -/
theorem pol_robust {M : ℕ} {B : Finset ℕ} (hB : Adm M B) {η x : ℝ} (hη : 0 ≤ η)
    (h5 : 5 * η < 1 / (M : ℝ))
    (h : ∀ v ∈ polU M B, 1 / (M : ℝ) - η ≤ dist1 (x * v + polSh M B v)) :
    ∀ j : ℕ, 1 ≤ j → j ≤ M - 1 → 1 / (M : ℝ) - 2 * η ≤ dist1 ((j : ℝ) * (2 * x)) := by
  intro j hj1 hj2
  by_contra hcon
  obtain ⟨v, hv, hd⟩ := robust_aux hB hη h5 ⟨j, hj1, hj2, not_le.mp hcon⟩
  have := h v hv
  linarith

/-- **R3: pinning** of near-maximal times to the grid `(1/(2M)) ℤ`. -/
theorem pol_pin {M : ℕ} {B : Finset ℕ} (hB : Adm M B) {η x : ℝ} (hη : 0 < η)
    (hη1 : 2 * η < 1 / ((M : ℝ) * (M + 1))) (h5 : 5 * η < 1 / (M : ℝ))
    (h : ∀ v ∈ polU M B, 1 / (M : ℝ) - η ≤ dist1 (x * v + polSh M B v)) :
    ∃ a : ℤ, |x - a / (2 * (M : ℝ))| ≤ η := by
  have hb := pol_robust hB hη.le h5 h
  obtain ⟨s, θ, hx, -, hθ⟩ := LonelyNPRegime.clock_lemma M hB.hM (2 * η) (by linarith) hη1
    (2 * x) (fun j hj1 hj2 => hb j hj1 hj2)
  refine ⟨s, ?_⟩
  have e : x - (s : ℝ) / (2 * (M : ℝ)) = θ / 2 := by
    have hx' : x = ((s : ℝ) / M + θ) / 2 := by linarith
    rw [hx']; ring
  rw [e, abs_div, abs_two]
  linarith

end ShiftedHardness

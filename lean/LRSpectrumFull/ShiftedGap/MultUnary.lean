import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.ShiftedHardness.ShiftPol
import LRSpectrumFull.ShiftedGap.Defs
import LRSpectrumFull.ShiftedGap.GoodK
import LRSpectrumFull.ShiftedGap.MultCount
import LRSpectrumFull.ShiftedGap.MultClause

/-!
# Multipliers for the unary classes (MISSING M1, part 3: the matching)

Seat LEAN_S1B, 2026-12-26.  STATUS: written, NOT compiled.

For a prime `p ≥ 37` and a class `(ρ, p)` with `0 ≤ ρ < p`, `ρ ∉ {1, 2}`, the multiplier `c ∈ [1, p-1]` is
*good* (`¬ UBad p ρ c`) when `dist1 (c (1 - ρ) / p) ≥ 1/32` and `dist1 (c (2 - ρ) / p) ≥ 1/32`.

* `ubad_card_c`: for fixed `ρ` at most `2 b₁` bad `c`, `b₁ = 2 ((p-1)/32) + 1`.
* `ubad_card_r`: for fixed `c` at most `2 b₁` bad `r`.
* `hall_unary`: Hall's condition for the bipartite graph (classes) × (multipliers), by the report's argument:
  if `|S| ≤ p - 1 - 2 b₁` one vertex already has enough neighbours; otherwise every `c` has a neighbour in `S`.
* `ugood_dist`: a good `c` reads `≥ 1/32` at every `x` with residue `1` or `2` modulo `p`.
-/

open Finset LonelyNP
open scoped Classical

namespace ShiftedGap

/-- `c` is a bad multiplier for the unary class `(ρ, p)`. -/
def UBad (p : ℕ) (ρ : ℤ) (c : ℕ) : Prop :=
  dist1 ((((c : ℤ) * (1 - ρ) : ℤ) : ℝ) / p) < 1 / 32 ∨
    dist1 ((((c : ℤ) * (2 - ρ) : ℤ) : ℝ) / p) < 1 / 32

lemma not_dvd_small (p : ℕ) (ρ k : ℤ) (h0 : 0 ≤ ρ) (hp : ρ < p) (hk0 : 0 ≤ k) (hkp : k < p)
    (hne : ρ ≠ k) : ¬ (p : ℤ) ∣ k - ρ := by
  intro hd
  have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
  omega

lemma ubad_card_c (p : ℕ) (hp : p.Prime) (ρ : ℤ) (h1 : ¬ (p : ℤ) ∣ 1 - ρ)
    (h2 : ¬ (p : ℤ) ∣ 2 - ρ) :
    ((Finset.range p).filter (fun c : ℕ => UBad p ρ c)).card ≤ 2 * (2 * ((p - 1) / 32) + 1) := by
  have hA := card_bad_prime p hp (1 - ρ) 0 h1
  have hB := card_bad_prime p hp (2 - ρ) 0 h2
  have hsub : (Finset.range p).filter (fun c : ℕ => UBad p ρ c) ⊆
      (Finset.range p).filter
        (fun u : ℕ => dist1 ((((u : ℤ) * (1 - ρ) + 0 : ℤ) : ℝ) / p) < 1 / 32) ∪
      (Finset.range p).filter
        (fun u : ℕ => dist1 ((((u : ℤ) * (2 - ρ) + 0 : ℤ) : ℝ) / p) < 1 / 32) := by
    intro c hc
    rw [Finset.mem_filter] at hc
    obtain ⟨hcr, hcb⟩ := hc
    unfold UBad at hcb
    rcases hcb with h | h
    · apply Finset.mem_union_left
      rw [Finset.mem_filter]
      exact ⟨hcr, by rw [add_zero]; exact h⟩
    · apply Finset.mem_union_right
      rw [Finset.mem_filter]
      exact ⟨hcr, by rw [add_zero]; exact h⟩
  have h3 := Finset.card_le_card hsub
  have h4 := Finset.card_union_le
    ((Finset.range p).filter
        (fun u : ℕ => dist1 ((((u : ℤ) * (1 - ρ) + 0 : ℤ) : ℝ) / p) < 1 / 32))
    ((Finset.range p).filter
        (fun u : ℕ => dist1 ((((u : ℤ) * (2 - ρ) + 0 : ℤ) : ℝ) / p) < 1 / 32))
  omega

lemma ubad_card_r (p : ℕ) (hp : p.Prime) (c : ℕ) (hc1 : 1 ≤ c) (hc2 : c < p) :
    ((Finset.range p).filter (fun r : ℕ => UBad p (r : ℤ) c)).card ≤
      2 * (2 * ((p - 1) / 32) + 1) := by
  have hm : ¬ (p : ℤ) ∣ -(c : ℤ) := by
    intro hd
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    omega
  have hA := card_bad_prime p hp (-(c : ℤ)) ((c : ℤ) * 1) hm
  have hB := card_bad_prime p hp (-(c : ℤ)) ((c : ℤ) * 2) hm
  have hsub : (Finset.range p).filter (fun r : ℕ => UBad p (r : ℤ) c) ⊆
      (Finset.range p).filter
        (fun u : ℕ => dist1 ((((u : ℤ) * (-(c : ℤ)) + (c : ℤ) * 1 : ℤ) : ℝ) / p) < 1 / 32) ∪
      (Finset.range p).filter
        (fun u : ℕ => dist1 ((((u : ℤ) * (-(c : ℤ)) + (c : ℤ) * 2 : ℤ) : ℝ) / p) < 1 / 32) := by
    intro r hr
    rw [Finset.mem_filter] at hr
    obtain ⟨hrr, hrb⟩ := hr
    unfold UBad at hrb
    rcases hrb with h | h
    · apply Finset.mem_union_left
      rw [Finset.mem_filter]
      refine ⟨hrr, ?_⟩
      have e : (r : ℤ) * (-(c : ℤ)) + (c : ℤ) * 1 = (c : ℤ) * (1 - (r : ℤ)) := by ring
      rw [e]; exact h
    · apply Finset.mem_union_right
      rw [Finset.mem_filter]
      refine ⟨hrr, ?_⟩
      have e : (r : ℤ) * (-(c : ℤ)) + (c : ℤ) * 2 = (c : ℤ) * (2 - (r : ℤ)) := by ring
      rw [e]; exact h
  have h3 := Finset.card_le_card hsub
  have h4 := Finset.card_union_le
    ((Finset.range p).filter
        (fun u : ℕ => dist1 ((((u : ℤ) * (-(c : ℤ)) + (c : ℤ) * 1 : ℤ) : ℝ) / p) < 1 / 32))
    ((Finset.range p).filter
        (fun u : ℕ => dist1 ((((u : ℤ) * (-(c : ℤ)) + (c : ℤ) * 2 : ℤ) : ℝ) / p) < 1 / 32))
  omega

/-- A good multiplier reads at least `1/32` at every `x` with residue `1` or `2` modulo `p`. -/
lemma ugood_dist (p : ℕ) (hp : 0 < p) (ρ : ℤ) (c : ℕ) (x : ℤ) (hx : R12 p x)
    (hnb : ¬ UBad p ρ c) : (1 : ℝ) / 32 ≤ dist1 ((c : ℝ) * ((x : ℝ) - ρ) / (p : ℝ)) := by
  have key : ∀ m : ℤ, x % (p : ℤ) = m →
      dist1 ((c : ℝ) * ((x : ℝ) - ρ) / (p : ℝ)) = dist1 ((((c : ℤ) * (m - ρ) : ℤ) : ℝ) / (p : ℝ)) := by
    intro m hm
    have hdec := Int.emod_add_mul_ediv x (p : ℤ)
    rw [hm] at hdec
    have e : (c : ℤ) * (x - ρ) = (c : ℤ) * (m - ρ) + (p : ℤ) * ((c : ℤ) * (x / (p : ℤ))) := by
      linear_combination (-(c : ℤ)) * hdec
    have h1 := dist1_div_add_mul ((c : ℤ) * (m - ρ)) ((c : ℤ) * (x / (p : ℤ))) p hp
    rw [← e] at h1
    have e2 : (c : ℝ) * ((x : ℝ) - ρ) / (p : ℝ) = (((c : ℤ) * (x - ρ) : ℤ) : ℝ) / (p : ℝ) := by
      first
      | (push_cast; ring)
      | push_cast
      | simp
    rw [e2]
    exact h1
  unfold UBad at hnb
  push_neg at hnb
  unfold R12 at hx
  rcases hx with h | h
  · rw [key 1 h]; exact hnb.1
  · rw [key 2 h]; exact hnb.2

/-- **Hall's condition for the unary classes of one prime `p ≥ 37`.**  `T` is the set of classes `(ρ, p)`,
`0 ≤ ρ < p`, `ρ ∉ {1, 2}`; the neighbourhood of `y` is the set of good multipliers in `[1, p-1]`. -/
theorem hall_unary (p : ℕ) (hp : p.Prime) (hp37 : 37 ≤ p) (T : Finset (ℤ × ℕ))
    (hT : ∀ y ∈ T, y.2 = p ∧ 0 ≤ y.1 ∧ y.1 < (p : ℤ) ∧ y.1 ≠ 1 ∧ y.1 ≠ 2)
    (s : Finset (ℤ × ℕ)) (hs : s ⊆ T) :
    s.card ≤ (s.biUnion (fun y => (Finset.Ico 1 p).filter (fun c : ℕ => ¬ UBad p y.1 c))).card := by
  obtain ⟨b1, hb1⟩ : ∃ b1 : ℕ, b1 = 2 * ((p - 1) / 32) + 1 := ⟨_, rfl⟩
  have h4b : 4 * b1 ≤ p - 1 := by omega
  -- every class has many good multipliers
  have H1 : ∀ y ∈ s, p - 1 ≤
      ((Finset.Ico 1 p).filter (fun c : ℕ => ¬ UBad p y.1 c)).card + 2 * b1 := by
    intro y hy
    obtain ⟨hy2, hy0, hyp, hy1, hy2'⟩ := hT y (hs hy)
    have hn1 : ¬ (p : ℤ) ∣ 1 - y.1 :=
      not_dvd_small p y.1 1 hy0 hyp (by norm_num) (by exact_mod_cast (by omega : 1 < p)) hy1
    have hn2 : ¬ (p : ℤ) ∣ 2 - y.1 :=
      not_dvd_small p y.1 2 hy0 hyp (by norm_num) (by exact_mod_cast (by omega : 2 < p)) hy2'
    have hbad := ubad_card_c p hp y.1 hn1 hn2
    have hsplit : ((Finset.Ico 1 p).filter (fun c : ℕ => UBad p y.1 c)).card +
        ((Finset.Ico 1 p).filter (fun c : ℕ => ¬ UBad p y.1 c)).card = (Finset.Ico 1 p).card :=
      card_filter_split (Finset.Ico 1 p) (fun c : ℕ => UBad p y.1 c)
    have hIco : (Finset.Ico 1 p).card = p - 1 := Nat.card_Ico 1 p
    have hsub : (Finset.Ico 1 p).filter (fun c : ℕ => UBad p y.1 c) ⊆
        (Finset.range p).filter (fun c : ℕ => UBad p y.1 c) := by
      intro c hc
      rw [Finset.mem_filter] at hc ⊢
      refine ⟨?_, hc.2⟩
      have := (Finset.mem_Ico.1 hc.1).2
      exact Finset.mem_range.2 this
    have := Finset.card_le_card hsub
    omega
  -- every multiplier is good for many classes
  have H2 : ∀ c ∈ Finset.Ico 1 p, (s.filter (fun y => UBad p y.1 c)).card ≤ 2 * b1 := by
    intro c hc
    obtain ⟨hc1, hc2⟩ := Finset.mem_Ico.1 hc
    have hr := ubad_card_r p hp c hc1 hc2
    have hinj : Set.InjOn (fun y : ℤ × ℕ => y.1.toNat) (↑(s.filter (fun y => UBad p y.1 c)) : Set (ℤ × ℕ)) := by
      intro y hy y' hy' hyy
      rw [Finset.mem_coe, Finset.mem_filter] at hy hy'
      obtain ⟨a1, a2, a3, a4, a5⟩ := hT y (hs hy.1)
      obtain ⟨b1', b2, b3, b4, b5⟩ := hT y' (hs hy'.1)
      have e1 : ((y.1.toNat : ℕ) : ℤ) = y.1 := Int.toNat_of_nonneg a2
      have e2 : ((y'.1.toNat : ℕ) : ℤ) = y'.1 := Int.toNat_of_nonneg b2
      have hyy' : y.1.toNat = y'.1.toNat := hyy
      have h12 : y.1 = y'.1 := by
        calc y.1 = ((y.1.toNat : ℕ) : ℤ) := e1.symm
          _ = ((y'.1.toNat : ℕ) : ℤ) := by rw [hyy']
          _ = y'.1 := e2
      exact Prod.ext h12 (a1.trans b1'.symm)
    have himg : (s.filter (fun y => UBad p y.1 c)).image (fun y : ℤ × ℕ => y.1.toNat) ⊆
        (Finset.range p).filter (fun r : ℕ => UBad p (r : ℤ) c) := by
      intro r hr'
      obtain ⟨y, hy, hyr⟩ := Finset.mem_image.1 hr'
      have hyr' : y.1.toNat = r := hyr
      subst hyr'
      rw [Finset.mem_filter] at hy
      obtain ⟨a1, a2, a3, a4, a5⟩ := hT y (hs hy.1)
      have e1 : ((y.1.toNat : ℕ) : ℤ) = y.1 := Int.toNat_of_nonneg a2
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · have : ((y.1.toNat : ℕ) : ℤ) < (p : ℤ) := by rw [e1]; exact a3
        exact_mod_cast this
      · rw [e1]; exact hy.2
    have h1 := Finset.card_image_of_injOn hinj
    have h2 := Finset.card_le_card himg
    omega
  by_cases hne : s.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]; simp
  obtain ⟨y0, hy0⟩ := hne
  by_cases hsmall : s.card ≤ ((Finset.Ico 1 p).filter (fun c : ℕ => ¬ UBad p y0.1 c)).card
  · exact hsmall.trans (Finset.card_le_card
      (Finset.subset_biUnion_of_mem
        (fun y : ℤ × ℕ => (Finset.Ico 1 p).filter (fun c : ℕ => ¬ UBad p y.1 c)) hy0))
  · push_neg at hsmall
    have hH1 := H1 y0 hy0
    have hs2 : 2 * b1 < s.card := by omega
    have hcov : Finset.Ico 1 p ⊆
        s.biUnion (fun y => (Finset.Ico 1 p).filter (fun c : ℕ => ¬ UBad p y.1 c)) := by
      intro c hc
      by_contra hnot
      have hall : ∀ y ∈ s, UBad p y.1 c := by
        intro y hy
        by_contra hny
        apply hnot
        rw [Finset.mem_biUnion]
        exact ⟨y, hy, Finset.mem_filter.2 ⟨hc, hny⟩⟩
      have hfil : s.filter (fun y => UBad p y.1 c) = s := Finset.filter_true_of_mem hall
      have := H2 c hc
      rw [hfil] at this
      omega
    have hcard : s.card ≤ p - 1 := by
      have hinj : Set.InjOn (fun y : ℤ × ℕ => y.1.toNat) (↑s : Set (ℤ × ℕ)) := by
        intro y hy y' hy' hyy
        rw [Finset.mem_coe] at hy hy'
        obtain ⟨a1, a2, a3, a4, a5⟩ := hT y (hs hy)
        obtain ⟨b1', b2, b3, b4, b5⟩ := hT y' (hs hy')
        have e1 : ((y.1.toNat : ℕ) : ℤ) = y.1 := Int.toNat_of_nonneg a2
        have e2 : ((y'.1.toNat : ℕ) : ℤ) = y'.1 := Int.toNat_of_nonneg b2
        have hyy' : y.1.toNat = y'.1.toNat := hyy
        have h12 : y.1 = y'.1 := by
          calc y.1 = ((y.1.toNat : ℕ) : ℤ) := e1.symm
            _ = ((y'.1.toNat : ℕ) : ℤ) := by rw [hyy']
            _ = y'.1 := e2
        exact Prod.ext h12 (a1.trans b1'.symm)
      have himg : s.image (fun y : ℤ × ℕ => y.1.toNat) ⊆ (Finset.range p).erase 1 := by
        intro r hr
        obtain ⟨y, hy, hyr⟩ := Finset.mem_image.1 hr
        have hyr' : y.1.toNat = r := hyr
        subst hyr'
        obtain ⟨a1, a2, a3, a4, a5⟩ := hT y (hs hy)
        have e1 : ((y.1.toNat : ℕ) : ℤ) = y.1 := Int.toNat_of_nonneg a2
        rw [Finset.mem_erase, Finset.mem_range]
        refine ⟨?_, ?_⟩
        · intro h1
          apply a4
          have := e1
          omega
        · have : ((y.1.toNat : ℕ) : ℤ) < (p : ℤ) := by rw [e1]; exact a3
          exact_mod_cast this
      have h1 := Finset.card_image_of_injOn hinj
      have h2 := Finset.card_le_card himg
      have h3 : ((Finset.range p).erase 1).card = p - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.2 (by omega))]
        simp
      omega
    calc s.card ≤ p - 1 := hcard
      _ = (Finset.Ico 1 p).card := (Nat.card_Ico 1 p).symm
      _ ≤ _ := Finset.card_le_card hcov

end ShiftedGap

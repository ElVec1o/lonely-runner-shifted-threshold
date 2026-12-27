import Mathlib
import LRSpectrumFull.LonelyNP
import LRSpectrumFull.ShiftedHardness.ShiftCNFSys
import LRSpectrumFull.ShiftedGap.Runners
import LRSpectrumFull.ShiftedGap.MultClause

/-!
# Structure of the class system of a 3-CNF formula (MISSING M1, part 4)

Seat LEAN_S1B, 2026-12-26.  STATUS: written, NOT compiled.

* `solves_zx`, `res12_of_solves`: a solution of the class system has residue `1` or `2` modulo every prime.
* `clause_mem_cnfS`, `clause_three`, `clause_of_mod`, `unary_idx`: shape of the classes.
* `dvd_qC_iff`, `card_clauses_same_q`: at most 8 clauses share a modulus `Q` (same variable set, three
  variables, two signs each).
* `hall_assign`: Hall's theorem packaged for a finite index set (injective choice).
-/

open Finset LonelyNP LonelyNPRegime
open scoped Classical

namespace ShiftedGap

open ShiftedHardness

lemma hw2_of_hw {ν : ℕ} (D : CNFData ν) (hw : ∀ C ∈ D.Φ, C.card = 3) :
    ∀ C ∈ D.Φ, 2 ≤ C.card := fun C hC => by
  have := hw C hC
  omega

/-- A solution of the class system solves `SolvesZX`. -/
lemma solves_zx {ν : ℕ} (D : CNFData ν) {x : ℤ} (hx : SolvesS (cnfS D) x) : D.SolvesZX x := by
  refine ⟨fun p hp h => ?_, fun rq hrq => ?_⟩
  · have hmem : ((0 : ℤ), p) ∈ cnfS D := by
      unfold cnfS LonelyNPPin.cnfSys
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨p, hp, rfl⟩)
    exact hx _ hmem ((Int.modEq_zero_iff_dvd).2 h)
  · have hmem : rq ∈ cnfS D := by
      unfold cnfS LonelyNPPin.cnfSys
      exact Finset.mem_union_right _ hrq
    exact hx rq hmem

lemma r12_of_modEq (p : ℕ) (hp : 3 ≤ p) (x : ℤ)
    (h : x ≡ 1 [ZMOD (p : ℤ)] ∨ x ≡ 2 [ZMOD (p : ℤ)]) : R12 p x := by
  have h1 : (1 : ℤ) % (p : ℤ) = 1 :=
    Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast (by omega : 1 < p))
  have h2 : (2 : ℤ) % (p : ℤ) = 2 :=
    Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast (by omega : 2 < p))
  unfold R12
  rcases h with h | h
  · left; exact (show x % (p : ℤ) = 1 % (p : ℤ) from h).trans h1
  · right; exact (show x % (p : ℤ) = 2 % (p : ℤ) from h).trans h2

lemma res12_of_solves {ν : ℕ} (D : CNFData ν) {x : ℤ} (hx : SolvesS (cnfS D) x) (i : Fin ν) :
    R12 (D.π i) x :=
  r12_of_modEq (D.π i) (D.hge3 i) x (D.res12 x (solves_zx D hx) i)

lemma clause_mem_cnfS {ν : ℕ} (D : CNFData ν) (C : Clause ν) (hC : C ∈ D.Φ) :
    ((D.rC C : ℤ), D.qC C) ∈ cnfS D := by
  unfold cnfS LonelyNPPin.cnfSys CNFData.X
  exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨C, hC, rfl⟩))

/-- A clause with three literals has three distinct variables `i, j, k` and `qC = π i π j π k`. -/
lemma clause_three {ν : ℕ} (D : CNFData ν) (C : Clause ν) (hC : C ∈ D.Φ) (h3 : C.card = 3) :
    ∃ i j k : Fin ν, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ D.qC C = D.π i * D.π j * D.π k := by
  obtain ⟨l1, l2, l3, h12, h13, h23, hC3⟩ := Finset.card_eq_three.1 h3
  have m1 : l1 ∈ C := by rw [hC3]; simp
  have m2 : l2 ∈ C := by rw [hC3]; simp
  have m3 : l3 ∈ C := by rw [hC3]; simp
  have d12 : l1.1 ≠ l2.1 := fun h => h12 (D.hdist C hC l1 m1 l2 m2 h)
  have d13 : l1.1 ≠ l3.1 := fun h => h13 (D.hdist C hC l1 m1 l3 m3 h)
  have d23 : l2.1 ≠ l3.1 := fun h => h23 (D.hdist C hC l2 m2 l3 m3 h)
  refine ⟨l1.1, l2.1, l3.1, d12, d13, d23, ?_⟩
  have hq : D.qC C = D.π l1.1 * (D.π l2.1 * D.π l3.1) := by
    unfold CNFData.qC
    rw [hC3, Finset.prod_insert
      (show l1 ∉ ({l2, l3} : Finset (Fin ν × Bool)) by simp [h12, h13]), Finset.prod_pair h23]
  rw [hq]
  ring

/-- The prime `π i` divides `qC C` iff `i` is a variable of `C`. -/
lemma dvd_qC_iff {ν : ℕ} (D : CNFData ν) (C : Clause ν) (i : Fin ν) :
    D.π i ∣ D.qC C ↔ ∃ b : Bool, (i, b) ∈ C := by
  constructor
  · intro h
    have hpr : Prime (D.π i) := (D.hprime i).prime
    unfold CNFData.qC at h
    obtain ⟨l, hl, hdl⟩ : ∃ l ∈ C, D.π i ∣ D.π l.1 := by
      first
      | exact hpr.exists_mem_finset_dvd h
      | exact (Prime.dvd_finsetProd_iff hpr _).1 h
    have heq : D.π i = D.π l.1 :=
      (Nat.prime_dvd_prime_iff_eq (D.hprime i) (D.hprime l.1)).1 hdl
    have hil : i = l.1 := D.hinj heq
    refine ⟨l.2, ?_⟩
    rw [hil]
    exact hl
  · rintro ⟨b, hb⟩
    exact Finset.dvd_prod_of_mem (fun l : Fin ν × Bool => D.π l.1) hb

/-- At most 8 clauses have a given modulus `Q`. -/
lemma card_clauses_same_q {ν : ℕ} (D : CNFData ν) (hw : ∀ C ∈ D.Φ, C.card = 3) (Q : ℕ) :
    (D.Φ.filter (fun C => D.qC C = Q)).card ≤ 8 := by
  by_cases hne : (D.Φ.filter (fun C => D.qC C = Q)).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]; simp
  obtain ⟨C0, hC0⟩ := hne
  rw [Finset.mem_filter] at hC0
  obtain ⟨hC0Φ, hC0Q⟩ := hC0
  obtain ⟨W, hW⟩ : ∃ W : Finset (Fin ν), W = Finset.univ.filter (fun i : Fin ν => D.π i ∣ Q) :=
    ⟨_, rfl⟩
  have hWmem : ∀ i, i ∈ W ↔ D.π i ∣ Q := by
    intro i; rw [hW, Finset.mem_filter]; simp
  have hvars : ∀ C ∈ D.Φ, D.qC C = Q → ∀ i, i ∈ W ↔ ∃ b : Bool, (i, b) ∈ C := by
    intro C hC hCQ i
    rw [hWmem, ← hCQ]
    exact dvd_qC_iff D C i
  have hWcard : W.card ≤ 3 := by
    have hsub : W ⊆ C0.image Prod.fst := by
      intro i hi
      obtain ⟨b, hb⟩ := (hvars C0 hC0Φ hC0Q i).1 hi
      exact Finset.mem_image.2 ⟨(i, b), hb, rfl⟩
    have h1 := Finset.card_le_card hsub
    have h2 : (C0.image Prod.fst).card ≤ C0.card := Finset.card_image_le
    have h3 := hw C0 hC0Φ
    omega
  obtain ⟨F, hF⟩ : ∃ F : Clause ν → Finset (Fin ν),
      ∀ C, F C = (C.filter (fun l => l.2 = true)).image Prod.fst := ⟨_, fun _ => rfl⟩
  have hFmem : ∀ C i, i ∈ F C ↔ (i, true) ∈ C := by
    intro C i
    rw [hF, Finset.mem_image]
    constructor
    · rintro ⟨l, hl, hli⟩
      rw [Finset.mem_filter] at hl
      obtain ⟨hlC, hl2⟩ := hl
      have hlt : l = (i, true) := Prod.ext hli hl2
      rw [← hlt]; exact hlC
    · intro h
      exact ⟨(i, true), Finset.mem_filter.2 ⟨h, rfl⟩, rfl⟩
  have key : ∀ (A A' : Clause ν), A ∈ D.Φ → D.qC A = Q → A' ∈ D.Φ → D.qC A' = Q →
      F A = F A' → A ⊆ A' := by
    intro A A' hA hAQ hA' hA'Q hFA l hl
    obtain ⟨i, b⟩ := l
    have hiW : i ∈ W := (hvars A hA hAQ i).2 ⟨b, hl⟩
    obtain ⟨b', hb'⟩ := (hvars A' hA' hA'Q i).1 hiW
    cases b
    · cases b'
      · exact hb'
      · exfalso
        have h1 : i ∈ F A' := (hFmem A' i).2 hb'
        rw [← hFA] at h1
        have h2 : (i, true) ∈ A := (hFmem A i).1 h1
        have h3 := D.hdist A hA _ h2 _ hl rfl
        simp at h3
    · have h1 : i ∈ F A := (hFmem A i).2 hl
      rw [hFA] at h1
      exact (hFmem A' i).1 h1
  have hinj : Set.InjOn F (↑(D.Φ.filter (fun C => D.qC C = Q)) : Set (Clause ν)) := by
    intro C hC C' hC' hFF
    rw [Finset.mem_coe, Finset.mem_filter] at hC hC'
    exact Finset.Subset.antisymm (key C C' hC.1 hC.2 hC'.1 hC'.2 hFF)
      (key C' C hC'.1 hC'.2 hC.1 hC.2 hFF.symm)
  have hsubP : (D.Φ.filter (fun C => D.qC C = Q)).image F ⊆ W.powerset := by
    intro S hS
    obtain ⟨C, hC, hCS⟩ := Finset.mem_image.1 hS
    have hCS' : F C = S := hCS
    subst hCS'
    rw [Finset.mem_filter] at hC
    rw [Finset.mem_powerset]
    intro i hi
    exact (hvars C hC.1 hC.2 i).2 ⟨true, (hFmem C i).1 hi⟩
  have h1 := Finset.card_image_of_injOn hinj
  have h2 := Finset.card_le_card hsubP
  rw [Finset.card_powerset] at h2
  have h3 : 2 ^ W.card ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hWcard
  calc (D.Φ.filter (fun C => D.qC C = Q)).card
      = ((D.Φ.filter (fun C => D.qC C = Q)).image F).card := h1.symm
    _ ≤ 2 ^ W.card := h2
    _ ≤ 2 ^ 3 := h3
    _ = 8 := by norm_num

/-- Shape of a class of the system whose modulus is the prime `π i`. -/
lemma unary_idx {ν : ℕ} (D : CNFData ν) (hw : ∀ C ∈ D.Φ, C.card = 3) (i : Fin ν) (y : ℤ × ℕ)
    (hy : y ∈ cnfS D) (h2 : y.2 = D.π i) :
    0 ≤ y.1 ∧ y.1 < (D.π i : ℤ) ∧ y.1 ≠ 1 ∧ y.1 ≠ 2 := by
  have hp3 := D.hge3 i
  rcases cnfS_cases D hy with ⟨j, hj⟩ | ⟨j, r, hr3, hrp, hj⟩ | ⟨C, hC, hj⟩
  · subst hj
    refine ⟨le_refl _, ?_, by simp, by simp⟩
    show (0 : ℤ) < (D.π i : ℤ)
    exact_mod_cast (by omega : 0 < D.π i)
  · subst hj
    have h2' : D.π j = D.π i := h2
    have hjp := D.hge3 j
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (0 : ℤ) ≤ (r : ℤ)
      exact Int.natCast_nonneg r
    · show (r : ℤ) < (D.π i : ℤ)
      have : r < D.π i := by omega
      exact_mod_cast this
    · show (r : ℤ) ≠ 1
      omega
    · show (r : ℤ) ≠ 2
      omega
  · exfalso
    subst hj
    have h2' : D.qC C = D.π i := h2
    exact clause_not_prime D (hw2_of_hw D hw) C hC i h2'

/-- A class whose modulus is a clause modulus is a clause class. -/
lemma clause_of_mod {ν : ℕ} (D : CNFData ν) (hw : ∀ C ∈ D.Φ, C.card = 3) (C0 : Clause ν)
    (hC0 : C0 ∈ D.Φ) (y : ℤ × ℕ) (hy : y ∈ cnfS D) (h2 : y.2 = D.qC C0) :
    ∃ C ∈ D.Φ, y = ((D.rC C : ℤ), D.qC C) := by
  rcases cnfS_cases D hy with ⟨j, hj⟩ | ⟨j, r, hr3, hrp, hj⟩ | ⟨C, hC, hj⟩
  · exfalso
    subst hj
    have h2' : D.π j = D.qC C0 := h2
    exact clause_not_prime D (hw2_of_hw D hw) C0 hC0 j h2'.symm
  · exfalso
    subst hj
    have h2' : D.π j = D.qC C0 := h2
    exact clause_not_prime D (hw2_of_hw D hw) C0 hC0 j h2'.symm
  · exact ⟨C, hC, hj⟩

/-- Hall's theorem for a finite index set: an injective choice `g y ∈ t y`. -/
lemma hall_assign {α : Type*} [DecidableEq α] (T : Finset α) (t : α → Finset ℕ)
    (h : ∀ s : Finset α, s ⊆ T → s.card ≤ (s.biUnion t).card) :
    ∃ g : α → ℕ, (∀ y ∈ T, g y ∈ t y) ∧ Set.InjOn g (T : Set α) := by
  have hH : ∀ s : Finset {y // y ∈ T}, s.card ≤ (s.biUnion (fun y => t y.1)).card := by
    intro s
    have h1 := h (s.image Subtype.val) (by
      intro y hy
      obtain ⟨z, _, hz⟩ := Finset.mem_image.1 hy
      rw [← hz]
      exact z.2)
    have h2 : (s.image Subtype.val).card = s.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have h3 : (s.image Subtype.val).biUnion t ⊆ s.biUnion (fun y => t y.1) := by
      intro c hc
      rw [Finset.mem_biUnion] at hc ⊢
      obtain ⟨y, hy, hcy⟩ := hc
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.1 hy
      refine ⟨z, hz, ?_⟩
      rw [hzy]
      exact hcy
    have h4 := Finset.card_le_card h3
    omega
  obtain ⟨f, hfinj, hf⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun y : {y // y ∈ T} => t y.1)).1 hH
  refine ⟨fun y => if hy : y ∈ T then f ⟨y, hy⟩ else 0, ?_, ?_⟩
  · intro y hy
    simp only [dif_pos hy]
    exact hf ⟨y, hy⟩
  · intro y hy y' hy' hyy
    have hy1 : y ∈ T := hy
    have hy2 : y' ∈ T := hy'
    simp only [dif_pos hy1, dif_pos hy2] at hyy
    exact congrArg Subtype.val (hfinj hyy)

end ShiftedGap

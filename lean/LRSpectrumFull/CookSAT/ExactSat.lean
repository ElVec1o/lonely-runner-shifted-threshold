/-
# Cook-Levin side, step 1: EXACT-ONE to 3-SAT (semantic correctness)

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  A continuous-integration build of this file is pending (see the repository README).

`exactToSat : XInst → List (List Lit)` turns every row `r` of an EXACT-ONE instance (row index `j`) into clauses of at most three literals:
two unit clauses `(w_{j,0})` and `(¬ w_{j,k})` (`k = |r|`), the chain clauses `(¬ w_{j,i} ∨ r_i ∨ w_{j,i+1})` for `i < k`
(`w_{j,i}` is read as "some entry at a position `≥ i` is true"), and the pair clauses `(¬ r_i ∨ ¬ r_{i'})` for positions `i < i' < k`
(positions, so that a repeated variable counts with multiplicity, as in `EXACT1`).  Variables: original `v ↦ 2v`, fresh `w_{j,i} ↦ 2·pair j i + 1`.

Main statement: `exact1_iff_sat3 : I ∈ EXACT1 ↔ exactToSat I ∈ SAT3`.  Polynomial time of `exactToSat` is in `ExactSatPT.lean`.
-/
import LRSpectrumFull.KarpCSP

namespace LonelyCx

/-- Original variable `v`. -/
def ovar (v : ℕ) : ℕ := 2 * v
/-- Fresh chain variable of row `j`, position `i`. -/
def wvar (j i : ℕ) : ℕ := 2 * Nat.pair j i + 1

def chainCl (j : ℕ) (ir : ℕ × ℕ) : List Lit :=
  [(wvar j ir.1, false), (ovar ir.2, true), (wvar j (ir.1 + 1), true)]

def pairCl (ia jb : ℕ × ℕ) : List (List Lit) :=
  if ia.1 < jb.1 then [[(ovar ia.2, false), (ovar jb.2, false)]] else []

def rowCl (j : ℕ) (r : List ℕ) : List (List Lit) :=
  [[(wvar j 0, true)], [(wvar j r.length, false)]]
  ++ ((List.range r.length).zip r).map (chainCl j)
  ++ ((List.range r.length).zip r).flatMap fun ia =>
      ((List.range r.length).zip r).flatMap fun jb => pairCl ia jb

/-- The reduction EXACT-ONE to 3-SAT. -/
def exactToSat (I : XInst) : List (List Lit) :=
  ((List.range I.length).zip I).flatMap fun jr => rowCl jr.1 jr.2

theorem ovar_inj {a b : ℕ} (h : ovar a = ovar b) : a = b := by unfold ovar at h; omega

/-! ## membership -/

theorem mem_rowCl (j : ℕ) (r : List ℕ) (c : List Lit) :
    c ∈ rowCl j r ↔ c = [(wvar j 0, true)] ∨ c = [(wvar j r.length, false)] ∨
      (∃ (i : ℕ) (hi : i < r.length), c = chainCl j (i, r[i])) ∨
      (∃ (i i' : ℕ) (hi : i < r.length) (hi' : i' < r.length), i < i' ∧
        c = [(ovar r[i], false), (ovar r[i'], false)]) := by
  simp only [rowCl, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatMap]
  constructor
  · rintro (((h | h) | ⟨⟨i, a⟩, h1, h2⟩) | ⟨⟨i, a⟩, h1, ⟨i', a'⟩, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨hi, rfl⟩ := (mem_enum _ _ _).1 h1
      exact Or.inr (Or.inr (Or.inl ⟨i, hi, h2.symm⟩))
    · obtain ⟨hi, rfl⟩ := (mem_enum _ _ _).1 h1
      obtain ⟨hi', rfl⟩ := (mem_enum _ _ _).1 h2
      unfold pairCl at h3
      by_cases hlt : i < i'
      · rw [if_pos hlt] at h3
        simp only [List.mem_singleton] at h3
        exact Or.inr (Or.inr (Or.inr ⟨i, i', hi, hi', hlt, h3⟩))
      · rw [if_neg hlt] at h3
        simp at h3
  · rintro (h | h | ⟨i, hi, h⟩ | ⟨i, i', hi, hi', hlt, h⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr ⟨(i, r[i]), (mem_enum _ _ _).2 ⟨hi, rfl⟩, h.symm⟩)
    · refine Or.inr ⟨(i, r[i]), (mem_enum _ _ _).2 ⟨hi, rfl⟩, (i', r[i']),
        (mem_enum _ _ _).2 ⟨hi', rfl⟩, ?_⟩
      unfold pairCl
      rw [if_pos hlt]
      simpa using h

theorem mem_exactToSat (I : XInst) (c : List Lit) :
    c ∈ exactToSat I ↔ ∃ (j : ℕ) (hj : j < I.length), c ∈ rowCl j I[j] := by
  unfold exactToSat
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨⟨j, r⟩, h1, h2⟩
    obtain ⟨hj, rfl⟩ := (mem_enum _ _ _).1 h1
    exact ⟨j, hj, h2⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨(j, I[j]), (mem_enum _ _ _).2 ⟨hj, rfl⟩, h⟩

theorem len_le_three (I : XInst) : ∀ cl ∈ exactToSat I, cl.length ≤ 3 := by
  intro cl hcl
  obtain ⟨j, hj, h⟩ := (mem_exactToSat I cl).1 hcl
  rcases (mem_rowCl _ _ _).1 h with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨i, i', hi, hi', hlt, rfl⟩ <;>
    simp [chainCl]

/-! ## counting exactly one with multiplicity -/

theorem filter_len_one (y : ℕ → Bool) : ∀ r : List ℕ, (r.filter y).length = 1 ↔
    (∃ (i : ℕ) (h : i < r.length), y r[i] = true) ∧
    ∀ (i i' : ℕ) (hi : i < r.length) (hi' : i' < r.length), i < i' →
      ¬(y r[i] = true ∧ y r[i'] = true)
  | [] => by simp
  | a :: t => by
    have ih := filter_len_one y t
    by_cases ha : y a = true
    · rw [List.filter_cons_of_pos ha, List.length_cons]
      have h0 : (t.filter y).length = 0 ↔ ∀ x ∈ t, y x ≠ true := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      simp only [Nat.add_eq_right]
      rw [h0]
      constructor
      · intro h
        refine ⟨⟨0, by simp, by simpa using ha⟩, ?_⟩
        intro i i' hi hi' hlt ⟨h1, h2⟩
        obtain ⟨k, rfl⟩ : ∃ k, i' = k + 1 := ⟨i' - 1, by omega⟩
        exact h _ (List.getElem_mem (by simpa using hi')) (by simpa using h2)
      · rintro ⟨-, h⟩ x hx hyx
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
        exact h 0 (k + 1) (by simp) (by simpa using hk) (by omega) ⟨by simpa using ha, by simpa using hyx⟩
    · have ha' : y a = false := by simpa using ha
      rw [List.filter_cons_of_neg ha, ih]
      constructor
      · rintro ⟨⟨i, hi, hy⟩, h⟩
        refine ⟨⟨i + 1, by simpa using hi, by simpa using hy⟩, ?_⟩
        intro i i' hi hi' hlt ⟨h1, h2⟩
        obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := by
          refine ⟨i - 1, ?_⟩
          rcases i with _ | i
          · simp [ha'] at h1
          · rfl
        obtain ⟨q, rfl⟩ : ∃ q, i' = q + 1 := ⟨i' - 1, by omega⟩
        exact h p q (by simpa using hi) (by simpa using hi') (by omega) ⟨by simpa using h1, by simpa using h2⟩
      · rintro ⟨⟨i, hi, hy⟩, h⟩
        obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := by
          refine ⟨i - 1, ?_⟩
          rcases i with _ | i
          · simp [ha'] at hy
          · rfl
        refine ⟨⟨p, by simpa using hi, by simpa using hy⟩, ?_⟩
        intro i i' hi hi' hlt ⟨h1, h2⟩
        exact h (i + 1) (i' + 1) (by simpa using hi) (by simpa using hi') (by omega)
          ⟨by simpa using h1, by simpa using h2⟩

/-! ## soundness: a satisfying assignment gives an EXACT-ONE solution -/

theorem sat_to_exact (I : XInst) (ν : ℕ → Bool)
    (hν : ∀ cl ∈ exactToSat I, ∃ l ∈ cl, ν l.1 = l.2) : I ∈ EXACT1 := by
  refine ⟨fun v => ν (ovar v), fun r hr => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hr
  set R := I[j] with hR
  have key : ∀ c, c ∈ rowCl j R → ∃ l ∈ c, ν l.1 = l.2 := fun c hc =>
    hν c ((mem_exactToSat I c).2 ⟨j, hj, hc⟩)
  have hU : ν (wvar j 0) = true := by
    obtain ⟨l, hl, h⟩ := key [(wvar j 0, true)] ((mem_rowCl _ _ _).2 (Or.inl rfl))
    simp only [List.mem_singleton] at hl
    subst hl; simpa using h
  have hZ : ν (wvar j R.length) = false := by
    obtain ⟨l, hl, h⟩ := key [(wvar j R.length, false)] ((mem_rowCl _ _ _).2 (Or.inr (Or.inl rfl)))
    simp only [List.mem_singleton] at hl
    subst hl; simpa using h
  have hC : ∀ (i : ℕ) (hi : i < R.length), ν (wvar j i) = true →
      ν (ovar R[i]) = true ∨ ν (wvar j (i + 1)) = true := by
    intro i hi hw
    obtain ⟨l, hl, h⟩ := key _ ((mem_rowCl _ _ _).2 (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))))
    simp only [chainCl, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · simp at h; rw [hw] at h; exact absurd h (by simp)
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)
  have hP : ∀ (i i' : ℕ) (hi : i < R.length) (hi' : i' < R.length), i < i' →
      ¬(ν (ovar R[i]) = true ∧ ν (ovar R[i']) = true) := by
    intro i i' hi hi' hlt ⟨h1, h2⟩
    obtain ⟨l, hl, h⟩ := key _ ((mem_rowCl _ _ _).2 (Or.inr (Or.inr (Or.inr ⟨i, i', hi, hi', hlt, rfl⟩))))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · simp at h; rw [h1] at h; exact absurd h (by simp)
    · simp at h; rw [h2] at h; exact absurd h (by simp)
  have hex : ∀ m, m ≤ R.length → ν (wvar j (R.length - m)) = true →
      ∃ (i : ℕ) (h : i < R.length), ν (ovar R[i]) = true := by
    intro m
    induction m with
    | zero => intro _ h; rw [Nat.sub_zero] at h; rw [hZ] at h; exact absurd h (by simp)
    | succ m ih =>
      intro hm hw
      have hlt : R.length - (m + 1) < R.length := by omega
      rcases hC _ hlt hw with h | h
      · exact ⟨_, hlt, h⟩
      · refine ih (by omega) ?_
        have : R.length - (m + 1) + 1 = R.length - m := by omega
        rw [this] at h; exact h
  have h1 := hex R.length le_rfl (by simpa using hU)
  exact (filter_len_one (fun v => ν (ovar v)) R).2 ⟨h1, hP⟩

/-! ## completeness: an EXACT-ONE solution gives a satisfying assignment -/

/-- The assignment: even `2v` is `y v`; odd `2·pair j i + 1` is "some position `t ≥ i` of row `j` is true". -/
def nuOf (I : XInst) (y : ℕ → Bool) (x : ℕ) : Bool :=
  if x % 2 = 0 then y (x / 2) else
    ((List.range (I.getD (Nat.unpair (x / 2)).1 []).length).any fun t =>
      decide ((Nat.unpair (x / 2)).2 ≤ t) && y ((I.getD (Nat.unpair (x / 2)).1 []).getD t 0))

theorem nuOf_ovar (I : XInst) (y : ℕ → Bool) (v : ℕ) : nuOf I y (ovar v) = y v := by
  unfold nuOf ovar
  have : 2 * v % 2 = 0 := by omega
  simp [this]

theorem nuOf_wvar (I : XInst) (y : ℕ → Bool) (j i : ℕ) :
    nuOf I y (wvar j i) = true ↔
      ∃ t, t < (I.getD j []).length ∧ i ≤ t ∧ y ((I.getD j []).getD t 0) = true := by
  unfold nuOf wvar
  have h1 : (2 * Nat.pair j i + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * Nat.pair j i + 1) / 2 = Nat.pair j i := by omega
  rw [if_neg h1, h2, Nat.unpair_pair]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]

theorem exact_to_sat (I : XInst) (hI : I ∈ EXACT1) : ∃ ν : ℕ → Bool,
    ∀ cl ∈ exactToSat I, ∃ l ∈ cl, ν l.1 = l.2 := by
  obtain ⟨y, hy⟩ := hI
  refine ⟨nuOf I y, fun cl hcl => ?_⟩
  obtain ⟨j, hj, h⟩ := (mem_exactToSat I cl).1 hcl
  have hg : I.getD j [] = I[j] := List.getD_eq_getElem _ _ hj
  have hrow := (filter_len_one y I[j]).1 (hy _ (List.getElem_mem hj))
  obtain ⟨⟨i0, hi0, hy0⟩, hpair⟩ := hrow
  have hgt : ∀ t (ht : t < I[j].length), (I.getD j []).getD t 0 = I[j][t] := by
    intro t ht; rw [hg]; exact List.getD_eq_getElem _ _ ht
  rcases (mem_rowCl _ _ _).1 h with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨i, i', hi, hi', hlt, rfl⟩
  · refine ⟨(wvar j 0, true), by simp, ?_⟩
    simp only
    rw [nuOf_wvar]
    exact ⟨i0, by rw [hg]; exact hi0, Nat.zero_le _, by rw [hgt _ hi0]; exact hy0⟩
  · refine ⟨(wvar j I[j].length, false), by simp, ?_⟩
    simp only
    have : ¬ (nuOf I y (wvar j I[j].length) = true) := by
      rw [nuOf_wvar]
      rintro ⟨t, ht, h3, -⟩
      rw [hg] at ht; omega
    simpa using this
  · by_cases hw : nuOf I y (wvar j i) = true
    · rw [nuOf_wvar] at hw
      obtain ⟨t, ht, h3, h4⟩ := hw
      rw [hg] at ht
      rw [hgt t ht] at h4
      by_cases hti : t = i
      · subst hti
        refine ⟨(ovar I[j][t], true), by simp [chainCl], ?_⟩
        simp only [nuOf_ovar]; exact h4
      · refine ⟨(wvar j (i + 1), true), by simp [chainCl], ?_⟩
        simp only
        rw [nuOf_wvar]
        exact ⟨t, by rw [hg]; exact ht, by omega, by rw [hgt t ht]; exact h4⟩
    · refine ⟨(wvar j i, false), by simp [chainCl], ?_⟩
      simpa using hw
  · by_cases ha : y I[j][i] = true
    · refine ⟨(ovar I[j][i'], false), by simp, ?_⟩
      simp only [nuOf_ovar]
      by_contra hb
      exact hpair i i' hi hi' hlt ⟨ha, by simpa using hb⟩
    · refine ⟨(ovar I[j][i], false), by simp, ?_⟩
      simp only [nuOf_ovar]
      simpa using ha

theorem exact1_iff_sat3 (I : XInst) : I ∈ EXACT1 ↔ exactToSat I ∈ SAT3 :=
  ⟨fun h => ⟨len_le_three I, exact_to_sat I h⟩, fun ⟨_, ν, hν⟩ => sat_to_exact I ν hν⟩

end LonelyCx

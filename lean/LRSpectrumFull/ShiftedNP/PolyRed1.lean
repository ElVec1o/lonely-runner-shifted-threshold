import LRSpectrumFull.KarpCSP

/-!
# Link 1: normalising 3-SAT

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  A continuous-integration build of this file is pending (see the repository README).

`SAT3N`: satisfiable CNF formulas (lists of clauses of literals `(variable, polarity)`) all of whose clauses have
2 or 3 literals on DISTINCT variables (the shape required by `LonelyNPRegime.CNFData`, Route R).
`normAll : List (List Lit) → List (List Lit)` and `sat3_iff_sat3N : φ ∈ SAT3 ↔ normAll φ ∈ SAT3N`.

Construction: original variable `v` becomes `2v`; the fresh variables are the odd numbers `1`, `3`.  A clause is
renamed, deduplicated by literal code, dropped if it contains a complementary pair, and padded:
no literal: the four 2-clauses on `1,3` (unsatisfiable); one literal `a`: `(a ∨ 1)`, `(a ∨ ¬1)`; otherwise unchanged.
Formulas with a clause of length above 3 go to a fixed unsatisfiable member-free formula `U0`.
-/

namespace ShiftedNP

open LonelyCx

/-- Normalised 3-SAT: clauses of 2 or 3 literals on distinct variables, and satisfiable. -/
def SAT3N : Set (List (List Lit)) :=
  {φ | (∀ cl ∈ φ, 2 ≤ cl.length ∧ cl.length ≤ 3 ∧ (cl.map Prod.fst).Nodup) ∧
    ∃ ν : ℕ → Bool, ∀ cl ∈ φ, ∃ l ∈ cl, ν l.1 = l.2}

def litCode (l : Lit) : ℕ := 2 * l.1 + (if l.2 then 1 else 0)
def codeLit (c : ℕ) : Lit := (c / 2, decide (c % 2 = 1))
def renL (l : Lit) : Lit := (2 * l.1, l.2)

lemma codeLit_litCode (l : Lit) : codeLit (litCode l) = l := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [codeLit, litCode] <;> omega

/-- The deduplicated codes of the renamed clause. -/
def csOf (cl : List Lit) : List ℕ := dedupL ((cl.map renL).map litCode)
def litsOf (cl : List Lit) : List Lit := (csOf cl).map codeLit

def tautB (cs : List ℕ) : Bool :=
  cs.any fun c => cs.any fun c' => decide (c / 2 = c' / 2) && decide (c ≠ c')

def pads (k : ℕ) : List (List Lit) :=
  if k = 0 then [[(1, true), (3, true)], [(1, false), (3, true)], [(1, true), (3, false)], [(1, false), (3, false)]]
  else if k = 1 then [[(1, true)], [(1, false)]] else [[]]

def normClause (cl : List Lit) : List (List Lit) :=
  if tautB (csOf cl) then [] else (pads (csOf cl).length).map fun p => litsOf cl ++ p

/-- Fixed unsatisfiable formula with clauses of two distinct variables. -/
def U0 : List (List Lit) :=
  [[(0, true), (1, true)], [(0, false), (1, true)], [(0, true), (1, false)], [(0, false), (1, false)]]

def normAll (φ : List (List Lit)) : List (List Lit) :=
  if φ.all (fun cl => decide (cl.length ≤ 3)) then φ.flatMap normClause else U0

/-! ### structure of the pieces -/

lemma mem_csOf {cl : List Lit} {c : ℕ} : c ∈ csOf cl ↔ ∃ l ∈ cl, litCode (renL l) = c := by
  unfold csOf
  rw [dedupL_mem]; simp

lemma mem_litsOf {cl : List Lit} {x : Lit} : x ∈ litsOf cl ↔ ∃ l ∈ cl, renL l = x := by
  unfold litsOf
  simp only [List.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨l, hl, rfl⟩ := mem_csOf.1 hc
    exact ⟨l, hl, by rw [codeLit_litCode]⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨_, mem_csOf.2 ⟨l, hl, rfl⟩, codeLit_litCode _⟩

lemma csOf_length (cl : List Lit) : (csOf cl).length ≤ cl.length := by
  unfold csOf
  rw [dedupL_eq]
  simp only [List.length_map]
  refine (List.length_filter_le _ _).trans ?_
  simp

lemma tautB_iff (cs : List ℕ) : tautB cs = true ↔ ∃ c ∈ cs, ∃ c' ∈ cs, c / 2 = c' / 2 ∧ c ≠ c' := by
  unfold tautB
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]

lemma litsOf_vars_nodup {cl : List Lit} (h : ¬ tautB (csOf cl) = true) :
    ((litsOf cl).map Prod.fst).Nodup := by
  have hn : (csOf cl).Nodup := by unfold csOf; exact dedupL_nodup _
  have : (litsOf cl).map Prod.fst = (csOf cl).map (fun c => c / 2) := by
    unfold litsOf; rw [List.map_map]; rfl
  rw [this]
  refine hn.map_on ?_
  intro x hx y hy hxy
  by_contra hne
  exact h ((tautB_iff _).2 ⟨x, hx, y, hy, hxy, hne⟩)

lemma litsOf_length (cl : List Lit) : (litsOf cl).length = (csOf cl).length := by
  unfold litsOf; simp

lemma litsOf_even {cl : List Lit} {x : Lit} (hx : x ∈ litsOf cl) : x.1 % 2 = 0 := by
  obtain ⟨l, -, rfl⟩ := mem_litsOf.1 hx
  simp [renL]

lemma pads_shape (k : ℕ) (p : List Lit) (hp : p ∈ pads k) :
    (p.map Prod.fst).Nodup ∧ (∀ x ∈ p, x.1 % 2 = 1) ∧
      (k = 0 → p.length = 2) ∧ (k = 1 → p.length = 1) ∧ (2 ≤ k → p.length = 0) := by
  unfold pads at hp
  split_ifs at hp with h0 h1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> refine ⟨by decide, ?_, ?_, ?_, ?_⟩ <;> simp <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> refine ⟨by decide, ?_, ?_, ?_, ?_⟩ <;> simp <;> omega
  · simp only [List.mem_singleton] at hp
    subst hp
    refine ⟨by simp, by simp, ?_, ?_, ?_⟩ <;> intros <;> simp_all

lemma normClause_shape {cl : List Lit} (hcl : cl.length ≤ 3) {C : List Lit} (hC : C ∈ normClause cl) :
    2 ≤ C.length ∧ C.length ≤ 3 ∧ (C.map Prod.fst).Nodup := by
  unfold normClause at hC
  split_ifs at hC with ht
  · simp at hC
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hC
    obtain ⟨hpn, hpo, h0, h1, h2⟩ := pads_shape _ p hp
    have hk := csOf_length cl
    have hL := litsOf_length cl
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append]
      rcases Nat.lt_or_ge (csOf cl).length 2 with h | h
      · interval_cases hh : (csOf cl).length
        · have := h0 rfl; omega
        · have := h1 rfl; omega
      · have := h2 h; omega
    · simp only [List.length_append]
      rcases Nat.lt_or_ge (csOf cl).length 2 with h | h
      · interval_cases hh : (csOf cl).length
        · have := h0 rfl; omega
        · have := h1 rfl; omega
      · have := h2 h; omega
    · rw [List.map_append, List.nodup_append]
      refine ⟨litsOf_vars_nodup ht, hpn, ?_⟩
      intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
      have h1 := litsOf_even hx
      have h2 := hpo y hy
      exact absurd (hab ▸ h1) (by omega)

lemma pads_false (k : ℕ) (ν : ℕ → Bool) : ∃ p ∈ pads k, ∀ x ∈ p, ν x.1 ≠ x.2 := by
  unfold pads
  split_ifs with h0 h1
  · cases h1' : ν 1 <;> cases h3 : ν 3
    · exact ⟨[(1, true), (3, true)], by simp, by simp [h1', h3]⟩
    · exact ⟨[(1, true), (3, false)], by simp, by simp [h1', h3]⟩
    · exact ⟨[(1, false), (3, true)], by simp, by simp [h1', h3]⟩
    · exact ⟨[(1, false), (3, false)], by simp, by simp [h1', h3]⟩
  · cases h1' : ν 1
    · exact ⟨[(1, true)], by simp, by simp [h1']⟩
    · exact ⟨[(1, false)], by simp, by simp [h1']⟩
  · exact ⟨[], by simp, by simp⟩

/-! ### correctness -/

lemma normClause_sat_fwd (ν : ℕ → Bool) {cl : List Lit} (hs : ∃ l ∈ cl, ν l.1 = l.2)
    {C : List Lit} (hC : C ∈ normClause cl) :
    ∃ x ∈ C, (fun y => if y % 2 = 0 then ν (y / 2) else true) x.1 = x.2 := by
  unfold normClause at hC
  split_ifs at hC with ht
  · simp at hC
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hC
    obtain ⟨l, hl, hν⟩ := hs
    refine ⟨renL l, List.mem_append_left _ (mem_litsOf.2 ⟨l, hl, rfl⟩), ?_⟩
    simp [renL, hν]

lemma normClause_sat_bwd (ν' : ℕ → Bool) {cl : List Lit}
    (h : ∀ C ∈ normClause cl, ∃ x ∈ C, ν' x.1 = x.2) :
    ∃ l ∈ cl, ν' (2 * l.1) = l.2 := by
  by_cases ht : tautB (csOf cl) = true
  · obtain ⟨c, hc, c', hc', h1, h2⟩ := (tautB_iff _).1 ht
    obtain ⟨l, hl, rfl⟩ := mem_csOf.1 hc
    obtain ⟨l', hl', rfl⟩ := mem_csOf.1 hc'
    obtain ⟨v, b⟩ := l
    obtain ⟨v', b'⟩ := l'
    have hv : v = v' := by
      cases b <;> cases b' <;> simp [litCode, renL] at h1 <;> omega
    subst hv
    have hb : b ≠ b' := by
      rintro rfl; exact h2 rfl
    cases hν : ν' (2 * v)
    · -- value false: pick the literal with polarity false
      by_cases hbf : b = false
      · exact ⟨(v, b), hl, by simp [hν, hbf]⟩
      · have : b' = false := by cases b <;> cases b' <;> simp_all
        exact ⟨(v, b'), hl', by simp [hν, this]⟩
    · by_cases hbt : b = true
      · exact ⟨(v, b), hl, by simp [hν, hbt]⟩
      · have : b' = true := by cases b <;> cases b' <;> simp_all
        exact ⟨(v, b'), hl', by simp [hν, this]⟩
  · obtain ⟨p, hp, hpf⟩ := pads_false (csOf cl).length ν'
    have hmem : litsOf cl ++ p ∈ normClause cl := by
      unfold normClause
      rw [if_neg ht]
      exact List.mem_map.2 ⟨p, hp, rfl⟩
    obtain ⟨x, hx, hxv⟩ := h _ hmem
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨l, hl, rfl⟩ := mem_litsOf.1 hx
      exact ⟨l, hl, hxv⟩
    · exact absurd hxv (hpf x hx)

lemma U0_unsat : U0 ∉ SAT3N := by
  rintro ⟨-, ν, hν⟩
  have h1 := hν [(0, true), (1, true)] (by simp [U0])
  have h2 := hν [(0, false), (1, true)] (by simp [U0])
  have h3 := hν [(0, true), (1, false)] (by simp [U0])
  have h4 := hν [(0, false), (1, false)] (by simp [U0])
  cases ha : ν 0 <;> cases hb : ν 1 <;> simp_all

theorem sat3_iff_sat3N (φ : List (List Lit)) : φ ∈ SAT3 ↔ normAll φ ∈ SAT3N := by
  unfold normAll
  by_cases hall : φ.all (fun cl => decide (cl.length ≤ 3)) = true
  · rw [if_pos hall]
    have h3 : ∀ cl ∈ φ, cl.length ≤ 3 := by simpa using hall
    constructor
    · rintro ⟨-, ν, hν⟩
      refine ⟨?_, fun y => if y % 2 = 0 then ν (y / 2) else true, ?_⟩
      · intro C hC
        obtain ⟨cl, hcl, hC⟩ := List.mem_flatMap.1 hC
        exact normClause_shape (h3 cl hcl) hC
      · intro C hC
        obtain ⟨cl, hcl, hC⟩ := List.mem_flatMap.1 hC
        exact normClause_sat_fwd ν (hν cl hcl) hC
    · rintro ⟨-, ν', hν'⟩
      refine ⟨h3, fun v => ν' (2 * v), fun cl hcl => ?_⟩
      exact normClause_sat_bwd ν' fun C hC => hν' C (List.mem_flatMap.2 ⟨cl, hcl, hC⟩)
  · rw [if_neg hall]
    have : ¬ (∀ cl ∈ φ, cl.length ≤ 3) := by simpa using hall
    exact ⟨fun h => absurd h.1 this, fun h => absurd h U0_unsat⟩

end ShiftedNP

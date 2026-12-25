import Mathlib
import LRSpectrumFull.ShiftedNP.PolyRed1
import LRSpectrumFull.ShiftedNP.Final

/-!
# Link 1b: a normalised formula is a Route R formula `CNFData`

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  A continuous-integration build of this file is pending (see the repository README).

For a list-formula `φ` whose clauses have 2 or 3 literals on distinct variables (`ShapeOK`), there are `ν` and
`D : CNFData ν` with all clauses of width at least 2 and `SatL φ ↔ Sat D.Φ` (variables `0..B` become `Fin (B+1)`,
the `i`-th system prime is the `(i+1)`-st prime, which is at least 3).  This construction is set-level (primes by
`Nat.nth`); it is NOT claimed to be a `PTime` map.  Combined with `shifted_np_summary`:
`φ ∈ SAT3N ↔ shList D M ∈ SHLONELY1` for some `D, M`, and `normAll_shape` shows `normAll φ` is always `ShapeOK`.
-/

namespace ShiftedNP

open LonelyCx LonelyNPRegime

def ShapeOK (φ : List (List Lit)) : Prop :=
  ∀ cl ∈ φ, 2 ≤ cl.length ∧ cl.length ≤ 3 ∧ (cl.map Prod.fst).Nodup

def SatL (φ : List (List Lit)) : Prop := ∃ ν : ℕ → Bool, ∀ cl ∈ φ, ∃ l ∈ cl, ν l.1 = l.2

lemma sat3N_iff (φ : List (List Lit)) : φ ∈ SAT3N ↔ ShapeOK φ ∧ SatL φ := Iff.rfl

lemma U0_shape : ShapeOK U0 := by
  intro cl hcl
  simp only [U0, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩

lemma normAll_shape (φ : List (List Lit)) : ShapeOK (normAll φ) := by
  unfold normAll
  split_ifs with h
  · intro C hC
    obtain ⟨cl, hcl, hC⟩ := List.mem_flatMap.1 hC
    have h3 : cl.length ≤ 3 := by simpa using List.all_eq_true.1 h cl hcl
    exact normClause_shape h3 hC
  · exact U0_shape

/-! ### the data -/

lemma le_sum_of_mem' : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.sum
  | [], x, h => by simp at h
  | a :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := le_sum_of_mem' l x h; simp; omega

/-- A bound for all variable names occurring in `φ`. -/
def bound (φ : List (List Lit)) : ℕ := (φ.flatten.map Prod.fst).sum

lemma le_bound {φ : List (List Lit)} {cl : List Lit} (hcl : cl ∈ φ) {x : Lit} (hx : x ∈ cl) :
    x.1 ≤ bound φ :=
  le_sum_of_mem' _ _ (List.mem_map.2 ⟨x, List.mem_flatten.2 ⟨cl, hcl, hx⟩, rfl⟩)

def finOf (m v : ℕ) : Fin (m + 1) := ⟨v % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

lemma finOf_val {m v : ℕ} (h : v ≤ m) : (finOf m v).val = v := Nat.mod_eq_of_lt (by omega)

def toClause (m : ℕ) (cl : List Lit) : Clause (m + 1) :=
  (cl.map fun x => (finOf m x.1, x.2)).toFinset

def toData (φ : List (List Lit)) : Finset (Clause (bound φ + 1)) :=
  (φ.map (toClause (bound φ))).toFinset

lemma clause_inj {φ : List (List Lit)} {cl : List Lit} (hcl : cl ∈ φ) (hn : (cl.map Prod.fst).Nodup)
    {x y : Lit} (hx : x ∈ cl) (hy : y ∈ cl)
    (h : (finOf (bound φ) x.1, x.2) = (finOf (bound φ) y.1, y.2)) : x = y := by
  have h1 : x.1 = y.1 := by
    have := congrArg (fun z => z.1.val) h
    simp only at this
    rwa [finOf_val (le_bound hcl hx), finOf_val (le_bound hcl hy)] at this
  exact List.inj_on_of_nodup_map hn hx hy h1

lemma mem_toClause {m : ℕ} {cl : List Lit} {l : Fin (m + 1) × Bool} :
    l ∈ toClause m cl ↔ ∃ x ∈ cl, (finOf m x.1, x.2) = l := by
  unfold toClause; simp

lemma toClause_card {φ : List (List Lit)} {cl : List Lit} (hcl : cl ∈ φ) (hn : (cl.map Prod.fst).Nodup) :
    (toClause (bound φ) cl).card = cl.length := by
  unfold toClause
  have hnd : (cl.map fun x => (finOf (bound φ) x.1, x.2)).Nodup :=
    (List.Nodup.of_map _ hn).map_on fun x hx y hy h => clause_inj hcl hn hx hy h
  rw [List.toFinset_card_of_nodup hnd]; simp

noncomputable def primeTab (ν : ℕ) : Fin ν → ℕ := fun i => Nat.nth Nat.Prime (i.val + 1)

/-- The Route R formula attached to a `ShapeOK` list formula. -/
noncomputable def cnfOf (φ : List (List Lit)) (hφ : ShapeOK φ) : CNFData (bound φ + 1) where
  π := primeTab _
  hprime := fun i => Nat.prime_nth_prime _
  hge3 := fun i => by
    have := Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.succ_pos i.val)
    rw [Nat.nth_prime_zero_eq_two] at this
    exact this
  hinj := fun i j h => by
    have := Nat.nth_injective Nat.infinite_setOf_prime h
    exact Fin.ext (by simpa using this)
  Φ := toData φ
  hne := fun C hC => by
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hC)
    have := toClause_card hcl (hφ cl hcl).2.2
    have h2 := (hφ cl hcl).1
    exact Finset.card_pos.1 (by omega)
  hdist := fun C hC l hl l' hl' h => by
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hC)
    obtain ⟨x, hx, rfl⟩ := mem_toClause.1 hl
    obtain ⟨y, hy, rfl⟩ := mem_toClause.1 hl'
    have hxy : x.1 = y.1 := by
      have := congrArg Fin.val h
      simp only at this
      rwa [finOf_val (le_bound hcl hx), finOf_val (le_bound hcl hy)] at this
    have := List.inj_on_of_nodup_map (hφ cl hcl).2.2 hx hy hxy
    rw [this]

lemma cnfOf_width (φ : List (List Lit)) (hφ : ShapeOK φ) : ∀ C ∈ (cnfOf φ hφ).Φ, 2 ≤ C.card := by
  intro C hC
  obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hC)
  rw [toClause_card hcl (hφ cl hcl).2.2]
  exact (hφ cl hcl).1

lemma sat_cnfOf (φ : List (List Lit)) (hφ : ShapeOK φ) : SatL φ ↔ Sat (cnfOf φ hφ).Φ := by
  show SatL φ ↔ Sat (toData φ)
  constructor
  · rintro ⟨ν, hν⟩
    refine ⟨fun i => ν i.val, fun C hC => ?_⟩
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hC)
    obtain ⟨x, hx, hνx⟩ := hν cl hcl
    refine ⟨(finOf (bound φ) x.1, x.2), mem_toClause.2 ⟨x, hx, rfl⟩, ?_⟩
    simp only
    rw [finOf_val (le_bound hcl hx)]; exact hνx
  · rintro ⟨a, ha⟩
    refine ⟨fun v => if h : v < bound φ + 1 then a ⟨v, h⟩ else false, fun cl hcl => ?_⟩
    have hC : toClause (bound φ) cl ∈ toData φ := List.mem_toFinset.2 (List.mem_map.2 ⟨cl, hcl, rfl⟩)
    obtain ⟨l, hl, hal⟩ := ha _ hC
    obtain ⟨x, hx, rfl⟩ := mem_toClause.1 hl
    refine ⟨x, hx, ?_⟩
    have hlt : x.1 < bound φ + 1 := by have := le_bound hcl hx; omega
    simp only [dif_pos hlt]
    have : (⟨x.1, hlt⟩ : Fin (bound φ + 1)) = finOf (bound φ) x.1 :=
      Fin.ext (by simp [finOf_val (le_bound hcl hx)])
    rw [this]; exact hal

/-- Set-level bridge: a `ShapeOK` list formula has a Route R instance with the same satisfiability. -/
theorem shapeOK_to_cnf (φ : List (List Lit)) (hφ : ShapeOK φ) :
    ∃ (ν : ℕ) (D : CNFData ν), (∀ C ∈ D.Φ, 2 ≤ C.card) ∧ (SatL φ ↔ Sat D.Φ) :=
  ⟨_, cnfOf φ hφ, cnfOf_width φ hφ, sat_cnfOf φ hφ⟩

end ShiftedNP

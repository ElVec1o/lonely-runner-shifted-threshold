/-
# Theorem G1: statement for every integer `C ≥ 2`, axiom audit.   STATUS: written, NOT compiled.

`G1_exists`  : for every integer `C ≥ 2` there is `a_C` (here `aLean C`, `aLean 2 = 52`) such that for every
               integer `a > a_C`, `GapRedSem a C` holds: for each 3-CNF a yes/no instance EXISTS (existence only, no
               computability; this is equivalent to the existence of one yes instance and is NOT a hardness statement).
               Hardness (many-one polynomial-time reductions from every `NPtm` language) is `gap_np_hard`,
               `gap_np_hard_tm` (NPHard.lean) and the polynomial-time map `G1_PT` (PTimeMap.lean).
`G1_kappa`   : the same in the normalisation `kappa = n ML` (existence only, as above).
`G1_not_both`: yes and no are disjoint (the promise is consistent).

Not claimed here: polynomial running time of the map (MISSING.md P1), the paper's constants `a_2 = 32`
(needs a prime in `[x, (1+o(1))x]`, MISSING.md C1), `a_2 = 28` with Lemma B (MISSING.md L3).
-/
import Mathlib
import LRSpectrumFull.GapHardness.Defs
import LRSpectrumFull.GapHardness.LemmaB
import LRSpectrumFull.GapHardness.Pad
import LRSpectrumFull.GapHardness.G1Plain

open LonelyNP LonelyNPRegime

namespace GapHardness

theorem G1_exists (C : ℕ) (hC : 2 ≤ C) : ∃ aC : ℕ, ∀ a : ℕ, aC < a → GapRedSem a C :=
  ⟨aLean C, fun a ha => G1_plain C (by omega) a ha⟩

/-- `kappa`-form: for `a > aLean C`, yes instances have `kappa = a n/(n+1)` (below `a`, tending to `a`)
and no instances have `ML < a/(C(n+1))`, i.e. `kappa < a n/(C (n+1))`. Existence of such V only; no computability. -/
theorem G1_kappa (C : ℕ) (hC : 1 ≤ C) (a : ℕ) (ha : aLean C + 1 ≤ a) (ν : ℕ)
    (Φ : Finset (Clause ν)) (hne : ∀ Cl ∈ Φ, Cl.Nonempty)
    (hdist : ∀ Cl ∈ Φ, ∀ l ∈ Cl, ∀ l' ∈ Cl, l.1 = l'.1 → l = l')
    (hcl : ∀ Cl ∈ Φ, Cl.card ≤ 3) :
    ∃ V : Finset ℕ, 0 < V.card ∧
      (Sat Φ → KappaIs V ((a : ℝ) * V.card / ((V.card : ℝ) + 1))) ∧ (¬ Sat Φ → GapNo V a C) := by
  obtain ⟨V, M, hM8, _, hc, hy, hn⟩ := G1_plain_sz C hC a ha ν Φ hne hdist hcl
  have ha1 : 1 ≤ a := by unfold aLean at ha; omega
  have hpos : 0 < V.card := by
    have h1 : 1 * 8 ≤ a * M := Nat.mul_le_mul ha1 (by omega)
    omega
  exact ⟨V, hpos, fun hsat => gapYes_kappa V a hpos (hy hsat), hn⟩

theorem G1_not_both (V : Finset ℕ) (a C : ℕ) (hC : 1 ≤ C) (hy : GapYes V a) (hn : GapNo V a C) :
    False := gap_disjoint V a C hC hy hn

end GapHardness

#print axioms GapHardness.G1_plain
#print axioms GapHardness.G1_plain_sz
#print axioms GapHardness.G1_exists
#print axioms GapHardness.pad_gap
#print axioms GapHardness.long_clock_B
#print axioms GapHardness.clock_decode_B

/-
# Normalisation, step 2: the `CNFData` of a reduced 3-CNF.   STATUS: written, NOT compiled.

Seat LEAN_FIX1, 2026-12-27 (task 4).  For `Φ : Finset (Clause ν)` with clauses of 2 or 3 literals on distinct variables,
`mkCNF Φ hc hd : CNFData (ν+1)` has
* primes `piP i = nth Prime (i+35)` (`>= 37`, injective, `O(i log i)`),
* clause set `padForm Φ` (exactly three literals, distinct variables, no repeated clause, nonempty),
and satisfies `hp`, `hw` of the unconditional S1 theorems, `Sat (mkCNF ..).Φ <-> Sat Φ`.
-/
import Mathlib
import LRSpectrumFull.LonelyNPRegime
import LRSpectrumFull.ShiftedGap.PrimeAssign
import LRSpectrumFull.ShiftedGap.PadForm

open Finset LonelyNPRegime

namespace ShiftedGap

noncomputable def mkCNF {ν : ℕ} (Φ : Finset (Clause ν))
    (hc : ∀ cl ∈ Φ, cl.card = 2 ∨ cl.card = 3)
    (hd : ∀ cl ∈ Φ, ∀ l ∈ cl, ∀ l' ∈ cl, l.1 = l'.1 → l = l') : CNFData (ν + 1) where
  π := fun i => piP i.val
  hprime := fun i => piP_prime i.val
  hge3 := fun i => by
    have := piP_ge i.val
    show 3 ≤ piP i.val
    omega
  hinj := fun i j h => Fin.ext (piP_injective h)
  Φ := padForm Φ
  hne := fun cl h => Finset.card_pos.1 (by rw [padForm_card3 hc cl h]; norm_num)
  hdist := padForm_dist hd

theorem mkCNF_hp {ν : ℕ} (Φ : Finset (Clause ν)) (hc : ∀ cl ∈ Φ, cl.card = 2 ∨ cl.card = 3)
    (hd : ∀ cl ∈ Φ, ∀ l ∈ cl, ∀ l' ∈ cl, l.1 = l'.1 → l = l') :
    ∀ i, 37 ≤ (mkCNF Φ hc hd).π i := fun i => by
  have := piP_ge i.val
  show 37 ≤ piP i.val
  omega

theorem mkCNF_hw {ν : ℕ} (Φ : Finset (Clause ν)) (hc : ∀ cl ∈ Φ, cl.card = 2 ∨ cl.card = 3)
    (hd : ∀ cl ∈ Φ, ∀ l ∈ cl, ∀ l' ∈ cl, l.1 = l'.1 → l = l') :
    ∀ C ∈ (mkCNF Φ hc hd).Φ, C.card = 3 := padForm_card3 hc

theorem mkCNF_sat {ν : ℕ} (Φ : Finset (Clause ν)) (hc : ∀ cl ∈ Φ, cl.card = 2 ∨ cl.card = 3)
    (hd : ∀ cl ∈ Φ, ∀ l ∈ cl, ∀ l' ∈ cl, l.1 = l'.1 → l = l') :
    Sat (mkCNF Φ hc hd).Φ ↔ Sat Φ := sat_padForm Φ

theorem mkCNF_pi_le {ν : ℕ} (Φ : Finset (Clause ν)) (hc : ∀ cl ∈ Φ, cl.card = 2 ∨ cl.card = 3)
    (hd : ∀ cl ∈ Φ, ∀ l ∈ cl, ∀ l' ∈ cl, l.1 = l'.1 → l = l') :
    ∀ i, (mkCNF Φ hc hd).π i ≤ pMax ν := fun i => by
  have hi : i.val ≤ ν := Nat.lt_succ_iff.1 i.2
  exact piP_le_pMax hi

theorem mkCNF_card_le {ν : ℕ} (Φ : Finset (Clause ν)) (hc : ∀ cl ∈ Φ, cl.card = 2 ∨ cl.card = 3)
    (hd : ∀ cl ∈ Φ, ∀ l ∈ cl, ∀ l' ∈ cl, l.1 = l'.1 → l = l') :
    (mkCNF Φ hc hd).Φ.card ≤ 2 * Φ.card := padForm_card_le Φ

end ShiftedGap

#print axioms ShiftedGap.mkCNF_sat

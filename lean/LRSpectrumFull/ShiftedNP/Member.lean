import LRSpectrumFull.ShiftedNP.Verify
import LRSpectrumFull.NPComplete

/-!
# SHLONELY is in `NPtm`

Written with AI assistance (Anthropic's Claude models), not human-reviewed.  Built module by module in the author's development tree; standard axioms only.  A continuous-integration build of this file is pending (see the repository README).

`NPtm` is the archive's NP for Mathlib multi-stack machines (`CLDefs.NPtm`): a `PTime` verifier, computed
by a `TM2ComputableInPolyTime` machine with finite alphabets, and witnesses of polynomially many bits.

* `PTime.checkS`: the verifier `checkS` of `Verify.lean` is in `PTime`.
* `shlonely_pullback`: for every `PTime` map `g : α → SInst`, `{a | g a ∈ SHLONELY} ∈ NPtm`.
* `shlonely_npTm : NPtm SHLONELY` (arbitrary rational threshold `p/q`) and
  `shlonely1_npTm : NPtm SHLONELY1` (threshold `1/(n+1)`, `n` the number of runners).

The witness is one natural number `k ≤ 2v + a` (`Verify.checkS_complete`), of at most `psize x + 2` bits.
Instances are lists of triples serialised as in the archive (`Enc`); numbers in binary.
-/

open LonelyCx LonelyNP

namespace ShiftedNP

section PT

variable {α : Type} [Enc α]

theorem PTime.dTest' {fp fq fX fD : α → ℕ} (hp : PTime fp) (hq : PTime fq) (hX : PTime fX)
    (hD : PTime fD) : PTime fun a => dTest (fp a) (fq a) (fX a) (fD a) := by
  have hr := hq.mul' (hX.mod' hD)
  exact ((hp.mul' hD).ble' hr).and' (hr.ble' ((hq.sub' hp).mul' hD))

theorem PTime.rtest' {fp fq fk : α → ℕ} {fx fy : α → Run} (hp : PTime fp) (hq : PTime fq)
    (hk : PTime fk) (hx : PTime fx) (hy : PTime fy) :
    PTime fun a => rtest (fp a) (fq a) (fk a) (fx a) (fy a) := by
  have hxv : PTime fun a => (fx a).1 := PTime.fst'.comp' hx
  have hxa : PTime fun a => (fx a).2.1 := PTime.fst'.comp' (PTime.snd'.comp' hx)
  have hxb : PTime fun a => (fx a).2.2 := PTime.snd'.comp' (PTime.snd'.comp' hx)
  have hyv : PTime fun a => (fy a).1 := PTime.fst'.comp' hy
  have hya : PTime fun a => (fy a).2.1 := PTime.fst'.comp' (PTime.snd'.comp' hy)
  have hyb : PTime fun a => (fy a).2.2 := PTime.snd'.comp' (PTime.snd'.comp' hy)
  have hN := (((hk.mul' hq).mul' hxb).add' (hp.mul' hxb)).sub' (hxa.mul' hq)
  have hX := ((hN.mul' hyv).mul' hyb).add'
    ((((hya.mul' hq).mul' hxb).mul' hxv).mul' (PTime.const' 1))
  have hD := ((hq.mul' hxb).mul' hxv).mul' hyb
  exact PTime.dTest' hp hq hX hD

theorem PTime.wfRB : PTime wfRB := by
  have h1 : PTime fun l : List Run => wfVB (l.map fun x => x.1) :=
    PTime.wfVB.comp' (PTime.list_map1 PTime.fst')
  have hc : PTime fun y : List Run × Run => decide (0 < y.2.2.2) :=
    (PTime.const' 1).ble' (PTime.snd'.comp' (PTime.snd'.comp' PTime.snd'))
  exact h1.and' (PTime.all' hc PTime.id')

end PT

theorem PTime.checkS : PTime checkS := by
  have hl : PTime fun z : SInst × ℕ => z.1.1 := PTime.fst'.comp' PTime.fst'
  have hp : PTime fun z : SInst × ℕ => z.1.2.1 := PTime.fst'.comp' (PTime.snd'.comp' PTime.fst')
  have hq : PTime fun z : SInst × ℕ => z.1.2.2 := PTime.snd'.comp' (PTime.snd'.comp' PTime.fst')
  have hk : PTime fun z : SInst × ℕ => z.2 := PTime.snd'
  -- inner `all` over `y`, context `(z, x)`
  have hrt : PTime fun u : ((SInst × ℕ) × Run) × Run =>
      rtest u.1.1.1.2.1 u.1.1.1.2.2 u.1.1.2 u.1.2 u.2 := by
    have h1 : PTime fun u : ((SInst × ℕ) × Run) × Run => u.1.1.1.2.1 :=
      hp.comp' (PTime.fst'.comp' PTime.fst')
    have h2 : PTime fun u : ((SInst × ℕ) × Run) × Run => u.1.1.1.2.2 :=
      hq.comp' (PTime.fst'.comp' PTime.fst')
    have h3 : PTime fun u : ((SInst × ℕ) × Run) × Run => u.1.1.2 :=
      hk.comp' (PTime.fst'.comp' PTime.fst')
    exact PTime.rtest' h1 h2 h3 (PTime.snd'.comp' PTime.fst') PTime.snd'
  have hall : PTime fun u : (SInst × ℕ) × Run =>
      u.1.1.1.all fun y => rtest u.1.1.2.1 u.1.1.2.2 u.1.2 u.2 y :=
    PTime.all' (c := fun v : ((SInst × ℕ) × Run) × Run =>
        rtest v.1.1.1.2.1 v.1.1.1.2.2 v.1.1.2 v.1.2 v.2) hrt (hl.comp' PTime.fst')
  have hcond : PTime fun u : (SInst × ℕ) × Run =>
      decide (u.2.2.1 * u.1.1.2.2 ≤ u.1.2 * u.1.1.2.2 * u.2.2.2 + u.1.1.2.1 * u.2.2.2) := by
    have ha : PTime fun u : (SInst × ℕ) × Run => u.2.2.1 :=
      PTime.fst'.comp' (PTime.snd'.comp' PTime.snd')
    have hb : PTime fun u : (SInst × ℕ) × Run => u.2.2.2 :=
      PTime.snd'.comp' (PTime.snd'.comp' PTime.snd')
    have hq' : PTime fun u : (SInst × ℕ) × Run => u.1.1.2.2 := hq.comp' PTime.fst'
    have hp' : PTime fun u : (SInst × ℕ) × Run => u.1.1.2.1 := hp.comp' PTime.fst'
    have hk' : PTime fun u : (SInst × ℕ) × Run => u.1.2 := hk.comp' PTime.fst'
    exact (ha.mul' hq').ble' (((hk'.mul' hq').mul' hb).add' (hp'.mul' hb))
  have hany : PTime fun z : SInst × ℕ =>
      z.1.1.any fun x => decide (x.2.1 * z.1.2.2 ≤ z.2 * z.1.2.2 * x.2.2 + z.1.2.1 * x.2.2) &&
        z.1.1.all fun y => rtest z.1.2.1 z.1.2.2 z.2 x y :=
    PTime.any' (c := fun u : (SInst × ℕ) × Run =>
      decide (u.2.2.1 * u.1.1.2.2 ≤ u.1.2 * u.1.1.2.2 * u.2.2.2 + u.1.1.2.1 * u.2.2.2) &&
        u.1.1.1.all fun y => rtest u.1.1.2.1 u.1.1.2.2 u.1.2 u.2 y) (hcond.and' hall) hl
  have hlen : PTime fun z : SInst × ℕ => decide (z.1.1.length = 0) :=
    (hl.length').beq' (PTime.const' 0)
  have hcase : PTime fun z : SInst × ℕ => decide (2 * z.1.2.1 ≤ z.1.2.2) &&
        z.1.1.any fun x => decide (x.2.1 * z.1.2.2 ≤ z.2 * z.1.2.2 * x.2.2 + z.1.2.1 * x.2.2) &&
          z.1.1.all fun y => rtest z.1.2.1 z.1.2.2 z.2 x y :=
    (((PTime.const' 2).mul' hp).ble' hq).and' hany
  exact ((PTime.wfRB.comp' hl).and' ((PTime.const' 1).ble' hq)).and'
    ((hlen.or' (hp.beq' (PTime.const' 0))).or' hcase)

/-! ## Size of the witness -/

theorem psize_run_le {l : List Run} {r : Run} (h : r ∈ l) :
    Nat.size r.1 ≤ psize l ∧ Nat.size r.2.1 ≤ psize l := by
  have h1 : psize r ≤ psize l := by
    unfold psize
    exact D.size_le_of_mem_toList (by rw [toList_enc]; exact List.mem_map_of_mem h)
  have h2 : psize r = Nat.size r.1 + Nat.size r.2.1 + Nat.size r.2.2 + 5 := by
    show (D.p (D.n r.1) (D.p (D.n r.2.1) (D.n r.2.2))).size = _
    simp only [D.size]; omega
  omega

theorem psize_inst_ge' (l : List Run) (p q : ℕ) : psize l ≤ psize ((l, p, q) : SInst) := by
  show (enc l).size ≤ (D.p (enc l) (D.p (D.n p) (D.n q))).size
  simp only [D.size]; omega

theorem witness_size (x : SInst) (k : ℕ) (hk : k = 0 ∨ ∃ r ∈ x.1, k ≤ 2 * r.1 + r.2.1) :
    Nat.size k ≤ psize x + 2 := by
  rcases hk with rfl | ⟨r, hr, hk⟩
  · simp
  · obtain ⟨h1, h2⟩ := psize_run_le hr
    have h3 := psize_inst_ge' x.1 x.2.1 x.2.2
    have hm : psize x.1 ≤ psize x := h3
    have e1 : r.1 < 2 ^ (psize x) :=
      (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    have e2 : r.2.1 < 2 ^ (psize x) :=
      (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    have e3 : k < 2 ^ (psize x + 2) := by
      rw [pow_add]; omega
    exact Nat.size_le.2 e3

/-! ## Membership -/

theorem shlonely_pullback {α : Type} [Enc α] {g : α → SInst} (hg : PTime g) :
    NPtm {a | g a ∈ SHLONELY} := by
  obtain ⟨c0, hc0⟩ := hg.psize_le
  have hR : PTime fun p : α × ℕ => checkS (g p.1, p.2) :=
    PTime.checkS.comp' ((hg.comp' PTime.fst').pair' PTime.snd')
  refine NPtm.of_ptime hR (c0 + 2) fun a => ?_
  constructor
  · intro ha
    obtain ⟨k, hk, hc⟩ := checkS_complete (g a) ha
    refine ⟨k, (witness_size _ k hk).trans ?_, hc⟩
    have h1 : psize (g a) ≤ (psize a + c0) ^ c0 := hc0 a
    set B := psize a + (c0 + 2) with hB
    have hB2 : 2 ≤ B := by omega
    have h4 : (psize a + c0) ^ c0 ≤ B ^ c0 := Nat.pow_le_pow_left (by omega) _
    have h5 : 1 ≤ B ^ c0 := Nat.one_le_pow _ _ (by omega)
    have h6 : 4 ≤ B ^ 2 := by nlinarith
    have h7 : B ^ (c0 + 2) = B ^ c0 * B ^ 2 := pow_add _ _ _
    nlinarith
  · rintro ⟨w, _, hv⟩
    exact checkS_sound _ w hv

/-- **SHLONELY is in `NPtm`** (rational threshold `p/q` part of the instance). -/
theorem shlonely_npTm : NPtm SHLONELY := by
  have h := shlonely_pullback (g := fun x : SInst => x) PTime.id'
  simpa using h

/-- **The threshold-`1/(n+1)` shifted problem is in `NPtm`.** -/
theorem shlonely1_npTm : NPtm SHLONELY1 := by
  have hg : PTime fun l : List Run => ((l, 1, l.length + 1) : SInst) :=
    PTime.id'.pair' ((PTime.const' 1).pair' (PTime.list_length.add' (PTime.const' 1)))
  exact shlonely_pullback hg

end ShiftedNP

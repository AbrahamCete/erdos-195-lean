import Erdos195.Descent

/-!
# An unbounded number of binary blocks is necessary

One block of a binary order has no `A B A` pattern of parities at any
dyadic node. A monotone map on positions labels consecutive blocks.
The argument needs only the indicated cut, not an infinite candidate.
-/

namespace Erdos195

/-- A root parity alternation forces a change of block. The test only
uses triples in the indicated segment. -/
def Breaks (p : Ranking) (l n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ a b c : ℤ, l ≤ p a → p a < p b → p b < p c → p c < n →
    a % 2 ≠ b % 2 → c % 2 ≠ b % 2 → f (p a) < f (p c)

def Blocks (p : Ranking) (l n : ℕ) (f : ℕ → ℕ) : Prop :=
  Monotone f ∧ AtNodes (fun q => Breaks q l n f) p

/-- Size of an interval including the four small representatives on both
sides of zero in every descendant down to depth `k`. -/
def coreSize : ℕ → ℕ
  | 0 => 4
  | k+1 => 2 * coreSize k + 1

theorem coreSize_eq (k : ℕ) : coreSize k + 1 = 5 * 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [coreSize, pow_succ]; omega

/-- Central anchors precede all entries of magnitude at least `B`. -/
def Prepared (p : Ranking) (k B : ℕ) : Prop :=
  4 < B ∧ ∀ x y : ℤ, x.natAbs ≤ coreSize k → B ≤ y.natAbs → p x < p y

variable {p : Ranking} {k B l n : ℕ} {b : ℤ} {f : ℕ → ℕ}

theorem prepared_exists (hp : Function.Injective p) (k : ℕ) : ∃ B, Prepared p k B := by
  obtain ⟨t, ht⟩ := horizon p (coreSize k)
  obtain ⟨R, hR⟩ := radius hp t
  exact ⟨R+5, by omega, fun x y hx hy => (ht x hx).trans_le (hR y (by omega))⟩

theorem Prepared.ready (h : Prepared p k B) : Ready p B := by
  have hc : 4 ≤ coreSize k := by
    have := coreSize_eq k
    have : 0 < (2:ℕ)^k := by positivity
    omega
  exact ⟨h.1, fun x y hx hy => h.2 x y (hx.trans hc) hy⟩

theorem Prepared.descend (h : Prepared p (k+1) B) {i : ℤ} (hi : i = 0 ∨ i = 1) :
    Prepared (child p i) k B := by
  refine ⟨h.1, ?_⟩
  intro x y hx hy
  have := h.1
  apply h.2
  · rw [coreSize]
    omega
  · omega

theorem Blocks.descend (h : Blocks p l n f) (i : ℤ) :
    Blocks (child p i) l n f :=
  ⟨h.1, AtNodes.descend h.2 i⟩

/-- With the pivot beyond the old radius each descent forces one new
block. The extremal witness also grows at least sixfold per level when
expressed in the parent coordinates. -/
theorem Pivot.steep (hp : Function.Injective p) (hg : Good p n)
    (hbl : Blocks p l n f) (hr : Prepared p k B) (hb : Pivot p n b)
    (hB : B ≤ b.natAbs) (c : ℕ)
    (hf : ∀ x : ℤ, b.natAbs ≤ x.natAbs → p x < n → l ≤ p x ∧ c ≤ f (p x)) :
    ∃ y : ℤ, p y < n ∧ c+k ≤ f (p y) ∧ 6^k*b.natAbs ≤ y.natAbs := by
  induction k generalizing p b c with
  | zero =>
    exact ⟨b, hb.1.1, (hf b le_rfl hb.1.1).2, by simp⟩
  | succ k ih =>
    obtain ⟨i, v, hi, hid, hv, hva, hgap⟩ := hb.next hp hg hr.ready hB
    obtain ⟨x, hxr, hxt, hxa⟩ := hb.twice hp hg.1 hr.ready hB i (by omega)
    obtain ⟨hxl, hxf⟩ := hf x (by omega) (hxt.trans hb.1.1)
    have hstep : ∀ y : ℤ, v.natAbs ≤ y.natAbs → child p i y < n →
        l ≤ child p i y ∧ c+1 ≤ f (child p i y) := by
      intro y hya hy
      have hyb := hgap y hya
      have hgain := AtNodes.root hbl.2 x b (2*y+i) hxl hxt hyb hy (by omega) (by omega)
      exact ⟨hxl.trans (hxt.trans hyb).le, Nat.succ_le_of_lt (hxf.trans_lt hgain)⟩
    obtain ⟨y, hy, hfy, hym⟩ := ih (child_inj hp i) (hg.descend i) (hbl.descend i)
      (hr.descend hi) hv (by omega) (c+1) hstep
    refine ⟨2*y+i, hy, by rw [← Nat.add_assoc, Nat.add_right_comm]; exact hfy, ?_⟩
    have hmul := Nat.mul_le_mul_left (6^k) hva
    rw [Nat.mul_succ] at hmul
    rw [pow_succ, Nat.mul_assoc, show 6*b.natAbs = 2*(3*b.natAbs) by omega,
      ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
    have hpow : 0 < (6:ℕ)^k := by positivity
    omega

/-- The first pivot may already have reflected old points. Its child is
fresh, so a cut gaining such a pivot needs more than `k` consecutive
binary blocks between the two cuts. -/
theorem Pivot.many_blocks (hp : Function.Injective p) (hg : Good p n)
    (hbl : Blocks p l n f) (hr : Prepared p (k+1) B) (hb : Pivot p n b)
    (hB : B ≤ b.natAbs) (hl : l ≤ p b) :
    ∃ y : ℤ, p y < n ∧ f l + k ≤ f (p y) := by
  obtain ⟨i, v, hi, _, hv, hva, hgap⟩ := hb.next hp hg hr.ready hB
  have hstep (x : ℤ) (hx : v.natAbs ≤ x.natAbs) (_ : child p i x < n) :
      l ≤ child p i x ∧ f l ≤ f (child p i x) :=
    ⟨hl.trans (hgap x hx).le, hbl.1 (hl.trans (hgap x hx).le)⟩
  obtain ⟨y, hy, hfy, _⟩ := hv.steep (child_inj hp i) (hg.descend i) (hbl.descend i)
    (hr.descend hi) (by omega) (f l) hstep
  exact ⟨2*y+i, hy, hfy⟩

end Erdos195

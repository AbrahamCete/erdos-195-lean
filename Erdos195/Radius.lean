import Erdos195.Prefix

/-! # A sharp finite obstruction: interface for the proof of the lower bound

The ranks may have gaps. Only the order of the first two points is fixed,
not their ranks. This makes the obstruction applicable on dyadic sublattices.

For the generated propositional proof we insert the cut itself as a sentinel,
encoded by B+1 (which is beyond the assumed radius B). Weak comparisons have the
advantage that reversal by contradiction does not need a side condition.
-/

namespace Erdos195

def FirstTwo (p : Ranking) : Prop :=
  p 0 < p 1 ∧ ∀ x : ℤ, x ≠ 0 → x ≠ 1 → p 1 < p x

def Covers (p : Ranking) (n r : ℕ) : Prop :=
  ∀ x : ℤ, x.natAbs ≤ r → p x < n

def Within (p : Ranking) (n r : ℕ) : Prop :=
  ∀ x : ℤ, r < x.natAbs → n ≤ p x

/-- Common comparison interface for the two sharp-radius proofs. -/
structure CutFrame (B : ℕ) where
  p : Ranking
  n : ℕ
  inj : Function.Injective p
  closed : Closed p n
  first : FirstTwo p
  cover : Covers p n 2
  lim : Within p n B
  pos : 0 < B

namespace CutFrame

variable {B : ℕ} (f : CutFrame B)

def rank (x : ℤ) := if x = ((B:ℤ)+1) then 2*f.n else 2*f.p x+1

def L (x y : ℤ) := f.rank x ≤ f.rank y


theorem rev {x y : ℤ} (h : f.L x y → False) : f.L y x :=
  le_of_not_ge h

theorem cmp {x y : ℤ} (h : f.L x y)
    (hx : x ≠ ((B:ℤ)+1)) (hy : y ≠ ((B:ℤ)+1)) (hne : x ≠ y) : f.p x < f.p y := by
  have := f.inj.ne hne
  simp [L, rank, hx, hy] at h
  omega

theorem old {x : ℤ} (h : f.L x ((B:ℤ)+1)) (hx : x ≠ ((B:ℤ)+1)) : f.p x < f.n := by
  simp [L, rank, hx] at h
  omega

theorem new {x : ℤ} (h : f.L ((B:ℤ)+1) x) : f.n ≤ f.p x := by
  by_cases hx : x = ((B:ℤ)+1)
  · exact f.lim _ (by rw [hx]; omega)
  simp [L, rank, hx] at h
  omega

theorem far (x : ℤ) (hx : B < x.natAbs) : f.L ((B:ℤ)+1) x := by
  have := f.lim x hx
  unfold L rank
  split_ifs <;> omega

theorem pass {x y : ℤ} (h : f.L x ((B:ℤ)+1)) (hy : B < y.natAbs) : f.L x y :=
  le_trans h (f.far y hy)

theorem cycle (x y z : ℤ) (h : x ≠ y) :
    f.L x y → f.L y z → f.L z x → False := by
  intro h₁ h₂ h₃
  have he := le_antisymm h₁ (le_trans h₂ h₃)
  have := f.inj.ne h
  unfold rank at he
  split_ifs at he <;> omega

theorem zero : f.L 1 0 → False := by
  intro h
  have := f.pos
  exact lt_asymm f.first.1 (f.cmp h (by omega) (by omega) (by decide))

theorem one (x : ℤ) (h : x ≠ 0 ∧ x ≠ 1 ∧ x ≠ ((B:ℤ)+1)) : f.L x 1 → False :=
  fun hx => lt_asymm (f.first.2 _ h.1 h.2.1) (f.cmp hx h.2.2 (by have := f.pos; omega) h.2.1)

theorem near (x : ℤ) (h : x.natAbs ≤ 2) : f.L ((B:ℤ)+1) x → False :=
  fun hx => not_lt_of_ge (f.new hx) (f.cover x h)

theorem close (a b c d : ℤ) (h : c = 2*b-a ∧ d = 3*b-2*a ∧
    a ≠ b ∧ a ≠ ((B:ℤ)+1) ∧ b ≠ ((B:ℤ)+1) ∧ 2*b-a ≠ ((B:ℤ)+1)) :
    f.L c ((B:ℤ)+1) → f.L a b → f.L b c → f.L c d → False := by
  obtain ⟨rfl, rfl, h⟩ := h
  intro hin hab hbc hcd
  have hc := f.old hin h.2.2.2
  have hd := f.closed a b (f.cmp hab h.2.1 h.2.2.1 h.1)
    (f.cmp hbc h.2.2.1 h.2.2.2 (by omega)) hc
  by_cases he : 3*b-2*a = ((B:ℤ)+1)
  · exact not_lt_of_ge (f.lim _ (by rw [he]; omega)) (hd.trans hc)
  exact lt_asymm hd (f.cmp hcd h.2.2.2 he (by omega))

end CutFrame

namespace Radius

structure Frame extends CutFrame 56 where
  compatible : Compatible p n

namespace Frame

variable (f : Frame)

def T (k : ℕ) (r i : ℤ) := Quiet (zoom f.p k r) f.n i

theorem rev0 {k : ℕ} {r : ℤ} (h : f.T k r 0 → False) : f.T k r 1 :=
  (f.compatible k r).resolve_left h

theorem rev1 {k : ℕ} {r : ℤ} (h : f.T k r 1 → False) : f.T k r 0 :=
  (f.compatible k r).resolve_right h

theorem demand (a b c d : ℤ) (k : ℕ) (r x y i : ℤ)
    (h : c = 2*b-a ∧ d = 3*b-2*a ∧ a ≠ 57 ∧ b ≠ 57 ∧ x % 2 ≠ y % 2 ∧
      a = 2^k*x+r ∧ b = 2^k*y+r ∧ y % 2 = i) :
    f.L b 57 → f.L a b → f.L 57 c → f.L 57 d → f.T k r i → False := by
  obtain ⟨rfl, rfl, h⟩ := h
  intro hb hab hc hd hq
  obtain ⟨ha', hb', hxy, rfl, rfl, hy⟩ := h
  have hne : (2:ℤ)^k*x+r ≠ 2^k*y+r := by
    intro he
    have := mul_left_cancel₀ (by positivity : (2:ℤ)^k ≠ 0) (add_right_cancel he)
    omega
  apply hq x y hy
  refine ⟨hxy, f.cmp hab ha' hb' hne, f.old hb hb', ?_, ?_⟩
  · unfold zoom
    rw [show (2:ℤ)^k*(2*y-x)+r = 2*(2^k*y+r)-(2^k*x+r) by ring]
    exact f.new hc
  · unfold zoom
    rw [show (2:ℤ)^k*(3*y-2*x)+r = 3*(2^k*y+r)-2*(2^k*x+r) by ring]
    exact f.new hd

end Frame
end Radius
end Erdos195

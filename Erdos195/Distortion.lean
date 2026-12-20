import Erdos195.Prefix

/-! # Local radial inversions, without any binary-order hypothesis

Consider a finite interval [-r,r] with arbitrary injective ranks. Impose
the radial comparisons from x to y only when |y| > 3|x|. Forty is the
first radius at which these constraints force a monotone four.
-/

namespace Erdos195

def Radial (p : Ranking) (r : ℕ) : Prop :=
  ∀ x y : ℤ, y.natAbs ≤ r → 3*x.natAbs < y.natAbs → p x < p y

def WindowFree (p : Ranking) (r : ℕ) : Prop :=
  ∀ a b : ℤ, a.natAbs ≤ r → (3*b-2*a).natAbs ≤ r →
    p a < p b → p b < p (2*b-a) → p (2*b-a) < p (3*b-2*a) → False

namespace Distortion

structure Frame where
  p : Ranking
  inj : Function.Injective p
  free : WindowFree p 40
  radial : Radial p 40

namespace Frame

variable (f : Frame)

def L (x y : ℤ) := f.p x ≤ f.p y

theorem rev {x y : ℤ} (h : f.L x y → False) : f.L y x := le_of_not_ge h

theorem cycle (x y z : ℤ) (h : x ≠ y) :
    f.L x y → f.L y z → f.L z x → False :=
  fun hab hbc hca => f.inj.ne h (le_antisymm hab (le_trans hbc hca))

theorem far (x y : ℤ) (h : y.natAbs ≤ 40 ∧ 3*x.natAbs < y.natAbs) : f.L x y :=
  (f.radial x y h.1 h.2).le

theorem ap (a b c d : ℤ) (h : a.natAbs ≤ 40 ∧ d.natAbs ≤ 40 ∧ a ≠ b ∧
    c = 2*b-a ∧ d = 3*b-2*a) :
    f.L a b → f.L b c → f.L c d → False := by
  obtain ⟨ha, hd, hn, rfl, rfl⟩ := h
  exact fun hab hbc hcd => f.free a b ha hd
    (lt_of_le_of_ne hab (f.inj.ne hn)) (lt_of_le_of_ne hbc (f.inj.ne (by omega)))
    (lt_of_le_of_ne hcd (f.inj.ne (by omega)))

end Frame
end Distortion
end Erdos195

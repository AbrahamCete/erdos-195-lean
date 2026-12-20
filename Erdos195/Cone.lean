import Erdos195.Direction

/-!
# Two observers of a jump

All the falling constraints for this lemma fit in [j,4j] with j positive.
In particular, none of them use the comparison at column zero.
-/

namespace Erdos195.Cone

structure Frame where
  R : RelationZ
  line : Line R
  given : ∀ a b : ℤ, ((a = 0 ∧ (b = 13 ∨ b = 15)) ∨
    (a = 37 ∧ b = 38) ∨ (a = 38 ∧ b = 39)) → R a b
  noFall : ∀ x d : ℤ, 0 < d → 1 ≤ x → x+2*d ≤ 59 → x+2*d ≤ 4*x →
    R (x+2*d) (x+d) → R (x+d) x → False
  noRise : ∀ x d : ℤ, 0 < d → 0 ≤ x → x+3*d ≤ 59 →
    R x (x+d) → R (x+d) (x+2*d) → R (x+2*d) (x+3*d) → False

namespace Frame
variable (f : Frame)

def L (x y : ℤ) := ¬f.R y x

theorem rev {x y : ℤ} (h : f.L x y → False) : f.L y x :=
  f.line.asymm (not_not.mp h)

theorem fixed (x y : ℤ) (h : (x = 0 ∧ (y = 13 ∨ y = 15)) ∨
    (x = 37 ∧ y = 38) ∨ (x = 38 ∧ y = 39)) : f.L y x → False :=
  fun hc => hc (f.given x y h)

theorem strict {x y : ℤ} (hn : x ≠ y) (h : f.L x y) : f.R x y :=
  (f.line.total hn).resolve_right h

theorem cycle (x y z : ℤ) (h : x ≠ y ∧ y ≠ z) :
    f.L x y → f.L y z → f.L z x → False :=
  fun hab hbc hca => hca (f.line.trans (f.strict h.1 hab) (f.strict h.2 hbc))

theorem falling (a b c : ℤ) (h : 1 ≤ c ∧ a ≤ 59 ∧ a ≤ 4*c ∧ b < a ∧ c = 2*b-a) :
    f.L a b → f.L b c → False := by
  have hf := f.noFall c (b-c) (by omega) (by omega) (by omega) (by omega)
  rw [show c+2*(b-c) = a by omega, show c+(b-c) = b by omega] at hf
  exact fun ha hb => hf (f.strict (by omega) ha) (f.strict (by omega) hb)

theorem rising (a b c d : ℤ) (h : 0 ≤ a ∧ d ≤ 59 ∧ a < b ∧ c = 2*b-a ∧ d = 3*b-2*a) :
    f.L a b → f.L b c → f.L c d → False := by
  have hr := f.noRise a (b-a) (by omega) (by omega) (by omega)
  rw [show a+(b-a) = b by omega, show a+2*(b-a) = c by omega,
    show a+3*(b-a) = d by omega] at hr
  exact fun ha hb hf => hr (f.strict (by omega) ha) (f.strict (by omega) hb)
    (f.strict (by omega) hf)

end Frame
end Erdos195.Cone

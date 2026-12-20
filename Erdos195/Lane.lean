import Erdos195.Direction

/-!
# An anchored minimum on the first two lanes

We use the least odd column at least fifteen among all dyadic lifts.
If both local phases are even, columns past 29 already have an earlier
neighbour in the next lane. The lemma below excludes the remaining
possibilities using only columns 0 through 108.
-/

namespace Erdos195.Lane

def FirstBit (a b : ℤ) := a%2 = 0 ∧ 30 ≤ a ∧ 30 ≤ b ∧ (b = a+1 ∨ b = a-1)
def SecondBit (a b : ℤ) := a%4 = 0 ∧ 60 ≤ a ∧ 60 ≤ b ∧ (b = a+2 ∨ b = a-2)
def Roster (a : ℤ) := (15 ≤ a ∧ a%2 = 1) ∨ (30 ≤ a ∧ a%4 = 2)

instance (a b) : Decidable (FirstBit a b) := by unfold FirstBit; infer_instance
instance (a b) : Decidable (SecondBit a b) := by unfold SecondBit; infer_instance
instance (a) : Decidable (Roster a) := by unfold Roster; infer_instance

structure Frame where
  R : RelationZ
  line : Line R
  n : ℤ
  cand : 15 ≤ n ∧ n ≤ 29 ∧ n%2 = 1
  first : ∀ i : ℤ, i ≠ n → Roster i → R n i
  given : ∀ a b : ℤ, ((a = 0 ∧ 0 < b) ∨ FirstBit a b ∨ SecondBit a b) → R a b
  noFall : ∀ x d : ℤ, 0 < d → 1 ≤ x → x+2*d ≤ 108 → x+2*d ≤ 5*x →
    R (x+2*d) (x+d) → R (x+d) x → False
  noRise : ∀ x d : ℤ, 0 < d → 0 ≤ x → x+3*d ≤ 108 →
    R x (x+d) → R (x+d) (x+2*d) → R (x+2*d) (x+3*d) → False

namespace Frame
variable (f : Frame)

def K (i : ℤ) := f.n = i
def N (i : ℤ) := ¬f.K i
def L (x y : ℤ) := ¬f.R y x

theorem rev {x y : ℤ} (h : f.L x y → False) : f.L y x :=
  f.line.asymm (not_not.mp h)

theorem take {i : ℤ} (h : f.N i → False) : f.K i := not_not.mp h
theorem deny {i : ℤ} (h : f.K i → False) : f.N i := h

theorem some : f.N 15 → f.N 17 → f.N 19 → f.N 21 → f.N 23 →
    f.N 25 → f.N 27 → f.N 29 → False := by
  have := f.cand
  unfold N K
  omega

theorem minimum (x y : ℤ) (h : y ≠ x ∧ Roster y) : f.K x → f.L y x → False := by
  intro hk hl
  unfold K at hk
  subst x
  exact hl (f.first y h.1 h.2)

theorem fixed (x y : ℤ) (h : (x = 0 ∧ 0 < y) ∨ FirstBit x y ∨ SecondBit x y) :
    f.L y x → False := fun hc => hc (f.given x y h)

theorem strict {x y : ℤ} (hn : x ≠ y) (h : f.L x y) : f.R x y :=
  (f.line.total hn).resolve_right h

theorem cycle (x y z : ℤ) (h : x ≠ y ∧ y ≠ z) :
    f.L x y → f.L y z → f.L z x → False :=
  fun hab hbc hca => hca (f.line.trans (f.strict h.1 hab) (f.strict h.2 hbc))

theorem falling (a b c : ℤ) (h : 1 ≤ c ∧ a ≤ 108 ∧ a ≤ 5*c ∧ b < a ∧ c = 2*b-a) :
    f.L a b → f.L b c → False := by
  have hf := f.noFall c (b-c) (by omega) (by omega) (by omega) (by omega)
  rw [show c+2*(b-c) = a by omega, show c+(b-c) = b by omega] at hf
  exact fun ha hb => hf (f.strict (by omega) ha) (f.strict (by omega) hb)

theorem rising (a b c d : ℤ) (h : 0 ≤ a ∧ d ≤ 108 ∧ a < b ∧ c = 2*b-a ∧ d = 3*b-2*a) :
    f.L a b → f.L b c → f.L c d → False := by
  have hr := f.noRise a (b-a) (by omega) (by omega) (by omega)
  rw [show a+(b-a) = b by omega, show a+2*(b-a) = c by omega,
    show a+3*(b-a) = d by omega] at hr
  exact fun ha hb hf => hr (f.strict (by omega) ha) (f.strict (by omega) hb)
    (f.strict (by omega) hf)

end Frame
end Erdos195.Lane

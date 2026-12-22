import Erdos195.SquallRays

/-!
# A finite interval with no turn across one particular time cut

Monotone triples are allowed in either color. The only prohibited
triples use **both** colors. Ranks of the two colors need not
alternate or satisfy any priority convention.
-/

namespace Erdos195.Gale

/-- Two-color threshold recorded as an integer, 1 for visited. -/
def paint (p : Ranking) (T : ℕ) (x : ℤ) : ℤ := if p x < T then 1 else 0

def Inside (l r x : ℤ) := l ≤ x ∧ x ≤ r

/-- A clean interval, and no monotone three straddling this cut. -/
structure Field (p : Ranking) (T : ℕ) (l r : ℤ) : Prop where
  inj : Function.Injective p
  free : ∀ a b c e, Inside l r a → Inside l r b → Inside l r c → Inside l r e →
    a+c = 2*b → b+e = 2*c →
    p a < p b → p b < p c → p c < p e → False
  same : ∀ a b c, Inside l r a → Inside l r b → Inside l r c →
    a+c = 2*b → p a < p b → p b < p c → paint p T a = paint p T c

def sub (p : Ranking) (x d : ℤ) : Ranking := fun i => p (x+i*d)

variable {p : Ranking} {T : ℕ} {l r a b c d x u v : ℤ}

theorem paint.bit (p : Ranking) (T : ℕ) (a : ℤ) :
    paint p T a = 0 ∨ paint p T a = 1 := by unfold paint;split <;> omega

theorem paint.sub (p : Ranking) (T : ℕ) (x d i : ℤ) :
    paint (Gale.sub p x d) T i = paint p T (x+i*d) := rfl

theorem Inside.shrink (h : Inside l r a) (g : Inside l r b) (ha : a ≤ c) (hb : c ≤ b) :
    Inside l r c := by unfold Inside at *;omega

theorem Inside.line (h : Inside l r (x+u*d)) (g : Inside l r (x+v*d))
    (i : ℤ) (hi : Inside u v i) : Inside l r (x+i*d) := by
  rcases le_total 0 d with hd|hd
  · exact h.shrink g (by have := hi.1;gcongr) (by have := hi.2;gcongr)
  · exact g.shrink h (add_le_add_right (mul_le_mul_of_nonpos_right hi.2 hd) _)
      (add_le_add_right (mul_le_mul_of_nonpos_right hi.1 hd) _)

theorem Field.line (w : Field p T l r) (hd : d ≠ 0)
    (hu : Inside l r (x+u*d)) (hv : Inside l r (x+v*d)) : Field (sub p x d) T u v := by
  have g := hu.line hv
  refine ⟨?_,?_,?_⟩
  · intro a b e
    exact mul_right_cancel₀ hd (add_left_cancel (w.inj e))
  · intro a b c e ha hb hc he f j
    apply w.free _ _ _ _ (g _ ha) (g _ hb) (g _ hc) (g _ he)
    · rw [show c=2*b-a by omega];ring
    · rw [show e=2*c-b by omega];ring
  · intro a b c ha hb hc f
    apply w.same _ _ _ (g _ ha) (g _ hb) (g _ hc)
    rw [show c=2*b-a by omega];ring

/-- Penalty is smaller for a visit closer to the cut, within either color. -/
def penalty (p : Ranking) (T : ℕ) (x : ℤ) := if p x < T then T - p x else p x

theorem Field.move (w : Field p T l r)
    (ha : Inside l r a) (hb : Inside l r b) (hc : Inside l r c) (he : a+c=2*b)
    (h : paint p T a ≠ paint p T b) (g : paint p T a ≠ paint p T c) :
    penalty p T c < penalty p T b := by
  have hn : b ≠ c := fun eq => h (by rw [show a=b by omega])
  have hi := w.inj.ne hn
  by_contra! hbad
  have h₀ : (p a < p b ∧ p b < p c) ∨ (p c < p b ∧ p b < p a) := by
    unfold penalty at hbad
    unfold paint at h g
    split_ifs at * <;> omega
  rcases h₀ with ⟨e,f⟩|⟨e,f⟩
  · exact g (w.same _ _ _ ha hb hc he e f)
  · exact g (w.same _ _ _ hc hb ha (by omega) e f).symm

end Erdos195.Gale

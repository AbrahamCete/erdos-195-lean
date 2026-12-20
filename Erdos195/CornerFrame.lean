import Erdos195.TunnelChord

/-!
# An alternating three-block obstruction

The points appear in three temporal blocks, each in arbitrary order:
[0,t), then [-t-l,0), then [t,2t+r). The two wing lengths therefore
exceed the first block length by l and r, respectively. All coordinates
are integers and we test only progressions inside their union.
-/

namespace Erdos195.Corner

open Direction

/-- No chronological four in the indicated half-open interval. -/
def Safe (R : RelationZ) (L H : ℤ) := ∀ a b c d : ℤ,
  L ≤ a → a < H → L ≤ d → d < H → c = 2*b-a → d = 2*c-b →
  R a b → R b c → R c d → False

/-- There are no assumptions on the internal ordering of a block. -/
structure Stage (R : RelationZ) (t l r : ℤ) : Prop extends Line R where
  first : ∀ a b, 0 ≤ a → a < t → -t-l ≤ b → b < 0 → R a b
  next : ∀ a b, -t-l ≤ a → a < 0 → t ≤ b → b < 2*t+r → R a b
  free : Safe R (-t-l) (2*t+r)

/-- An inward ordered triple, lying entirely in the last block. -/
def Inward (R : RelationZ) (t r a d : ℤ) :=
  t ≤ a ∧ 0 < d ∧ a+2*d < 2*t+r ∧ R (a+2*d) (a+d) ∧ R (a+d) a

variable {R : RelationZ} {t l r u x z : ℤ}

theorem Stage.window (h : Stage R t l r) (ht : 0 ≤ t) (hl : 0 ≤ l)
    (hn : ¬∃ a d, Inward R t r a d) : Window R t (2*t+r-1) := by
  refine ⟨h.toLine,fun a d ha hd hb hi hj => hn ⟨a,d,ha,hd,by omega,hi,hj⟩,?_⟩
  intro a d ha hd hb
  exact h.free a (a+d) (a+2*d) (a+3*d)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Geometry of the five short certificates. -/
structure Admissible (t l r u x z : ℤ) : Prop where
  anchor : 0 ≤ u
  left : 0 < x
  middle : 2*x ≤ z
  top : z+2*u < t
  shoulder : 2*z-3*x < t
  past : 2*z+u ≤ t+l
  low₁ : t ≤ 2*z+3*u
  low₂ : t ≤ 3*z-4*x
  low₃ : t ≤ 2*z+u-2*x
  high₁ : 3*z+4*u < 2*t+r
  high₂ : 4*z-5*x < 2*t+r
  high₃ : 4*z+2*u-3*x < 2*t+r

/-- The five progressions. Two comparisons in the first block are
forced by the first two rises. They force two comparisons in the left
wing, which join up against the third rise. -/
theorem Stage.trade (h : Stage R t l r) (p : Admissible t l r u x z)
    (h₁ : R (2*z+3*u) (3*z+4*u)) (h₂ : R (3*z-4*x) (4*z-5*x))
    (h₃ : R (2*z+u-2*x) (4*z+2*u-3*x)) : False := by
  obtain ⟨hu,hx,hz,ht,hw,hy,hl₁,hl₂,hl₃,hh₁,hh₂,hh₃⟩ := p
  have far (a b : ℤ) (ha : 0 ≤ a) (ha' : a < t) (hb : t ≤ b) (hb' : b < 2*t+r) : R a b :=
    h.trans (h.first a (-x) ha ha' (by omega) (by omega))
      (h.next _ _ (by omega) (by omega) hb hb')
  have e₁ : R (z+2*u) u := by
    apply (h.total (by omega : z+2*u ≠ u)).resolve_right
    intro e
    exact h.free u (z+2*u) (2*z+3*u) (3*z+4*u)
      (by omega) (by omega) (by omega) hh₁ (by omega) (by omega) e
      (far _ _ (by omega) ht hl₁ (by omega)) h₁
  have e₂ : R (2*z-3*x) (z-2*x) := by
    apply (h.total (by omega : 2*z-3*x ≠ z-2*x)).resolve_right
    intro e
    exact h.free (z-2*x) (2*z-3*x) (3*z-4*x) (4*z-5*x)
      (by omega) (by omega) (by omega) hh₂ (by omega) (by omega) e
      (far _ _ (by omega) hw hl₂ (by omega)) h₂
  have e₃ : R (-(2*z+u)) (-z) := by
    apply (h.total (by omega : -(2*z+u) ≠ -z)).resolve_right
    exact h.free (z+2*u) u (-z) (-(2*z+u))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e₁
      (h.first _ _ hu (by omega) (by omega) (by omega))
  have e₄ : R (-z) (-x) := by
    apply (h.total (by omega : -z ≠ -x)).resolve_right
    exact h.free (2*z-3*x) (z-2*x) (-x) (-z)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e₂
      (h.first _ _ (by omega) (by omega) (by omega) (by omega))
  exact h.free (-(2*z+u)) (-x) (2*z+u-2*x) (4*z+2*u-3*x)
    (by omega) (by omega) (by omega) hh₃ (by omega) (by omega)
    (h.trans e₃ e₄) (h.next _ _ (by omega) (by omega) hl₃ (by omega)) h₃

end Erdos195.Corner

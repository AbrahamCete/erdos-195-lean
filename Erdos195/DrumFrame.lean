import Erdos195.RayOrder

/-!
# Six local rules for turns on progression lines

A turn is centred at the middle of a monotone triple. The spacing
parameter rules out *pairs* of such turns at fewer than that many
steps on a common line. Nothing is imposed on the order type here.
-/

namespace Erdos195.Drum

def dual (R : RelationZ) : RelationZ := fun x y => R y x

def Center (R : RelationZ) (x d : ℤ) := R (x-d) x ↔ R x (x+d)

structure Spaced (R : RelationZ) (m : ℤ) : Prop extends Line R where
  separate : ∀ x d n : ℤ, d ≠ 0 → 0 < n → n < m →
    Center R x d → Center R (x+n*d) d → False

/-- Two local extrema and a pair of flanking turns. Doubling the
stride and reversing time preserves this configuration. -/
structure Pulse (R : RelationZ) (x d : ℤ) : Prop where
  east : R x (x+d)
  west : R x (x-d)
  low : R (x-2*d) x
  high : R (x+2*d) x
  left : Center R (x-2*d) d ∨ Center R (x-3*d) d
  right : Center R (x+2*d) d ∨ Center R (x+3*d) d

variable {R : RelationZ} {x d : ℤ}

theorem dual_center (l : Line R) (hd : d ≠ 0) : Center (dual R) x d ↔ Center R x d := by
  unfold Center dual
  rw [l.flip (show x-d ≠ x by omega),l.flip (show x ≠ x+d by omega)]
  tauto

inductive Test where
  | Edge | Beat | Near | Six | Wide | Third
  deriving DecidableEq

def Test.bound : Test → ℤ
  | .Edge | .Beat | .Near => 4
  | .Six => 6
  | .Wide => 7
  | .Third => 17

def Start (R : RelationZ) := R (-1) 0 ∧ Center R 0 1

def Claim (R : RelationZ) : Test → Prop
  | .Edge => Pulse R 0 1 ∧ ¬R 0 4
  | .Beat => Pulse R 0 1 ∧ ¬Center R 4 2 ∧ ¬Center R 6 2
  | .Near => Start R ∧ (∃ i : ℤ, 4 ≤ i ∧ i ≤ 6 ∧ Center R i 1) ∧
      ¬Pulse R 2 1 ∧ ¬Pulse (dual R) 3 1
  | .Six => Start R ∧ Center R 6 1
  | .Wide => Start R ∧ ∃ i : ℤ, 7 ≤ i ∧ i ≤ 16 ∧ Center R i 1
  | .Third => Start R ∧ ∀ i : ℤ, -8 ≤ i ∧ i ≤ 7 ∧ i%3 = 1 → ¬Center R i 3

structure Frame (t : Test) where
  R : RelationZ
  order : Spaced R t.bound
  input : Claim R t

namespace Frame

variable {t : Test} (f : Frame t)

def L (x y : ℤ) := ¬f.R y x
def T (x d : ℤ) := Center f.R x d
def Q (x d : ℤ) := ¬f.T x d

theorem rev {x y : ℤ} (h : f.L x y → False) : f.L y x :=
  f.order.asymm (not_not.mp h)

theorem denyT {x d : ℤ} (h : f.T x d → False) : f.Q x d := h

theorem denyQ {x d : ℤ} (h : f.Q x d → False) : f.T x d := not_not.mp h

theorem strict {x y : ℤ} (hn : x ≠ y) (h : f.L x y) : f.R x y :=
  (f.order.total hn).resolve_right h

theorem cycle (x y z : ℤ) (h : x ≠ y ∧ y ≠ z) :
    f.L x y → f.L y z → f.L z x → False :=
  fun hab hbc hca => hca (f.order.trans (f.strict h.1 hab) (f.strict h.2 hbc))

theorem up (x d : ℤ) (h : 0 < d) :
    f.L (x-d) x → f.L x (x+d) → f.Q x d → False := by
  intro a b q
  exact q ⟨fun _ => f.strict (by omega) b,fun _ => f.strict (by omega) a⟩

theorem down (x d : ℤ) (_h : 0 < d) :
    f.L x (x-d) → f.L (x+d) x → f.Q x d → False :=
  fun a b q => q ⟨fun h => False.elim (a h),fun h => False.elim (b h)⟩

theorem dip (x d : ℤ) (h : 0 < d) :
    f.L x (x-d) → f.L x (x+d) → f.T x d → False :=
  fun a b z => a (z.mpr (f.strict (by omega) b))

theorem peak (x d : ℤ) (h : 0 < d) :
    f.L (x-d) x → f.L (x+d) x → f.T x d → False :=
  fun a b z => b (z.mp (f.strict (by omega) a))

theorem apart (x y d k : ℤ) (h : d ≠ 0 ∧ 0 < k ∧ k < t.bound ∧ y = x+k*d) :
    f.T x d → f.T y d → False := by
  rw [h.2.2.2]
  exact f.order.separate x d k h.1 h.2.1 h.2.2.1

private theorem motor (h : t = .Edge ∨ t = .Beat) : Pulse f.R 0 1 := by
  rcases h with rfl|rfl <;> exact f.input.1

theorem east (h : t = .Edge ∨ t = .Beat) : f.L 1 0 → False := fun r => r (f.motor h).east

theorem west (h : t = .Edge ∨ t = .Beat) : f.L (-1) 0 → False := fun r => r (f.motor h).west

theorem low (h : t = .Edge ∨ t = .Beat) : f.L 0 (-2) → False := fun r => r (f.motor h).low

theorem high (h : t = .Edge ∨ t = .Beat) : f.L 0 2 → False := fun r => r (f.motor h).high

theorem left (h : t = .Edge ∨ t = .Beat) : f.Q (-2) 1 → f.Q (-3) 1 → False :=
  fun a b => (f.motor h).left.elim a b

theorem right (h : t = .Edge ∨ t = .Beat) : f.Q 2 1 → f.Q 3 1 → False :=
  fun a b => (f.motor h).right.elim a b

theorem loss (g : Frame .Edge) : g.L 0 4 → False := fun r => g.input.2 (g.strict (by decide) r)

theorem loss4 (g : Frame .Beat) : g.T 4 2 → False := g.input.2.1

theorem loss6 (g : Frame .Beat) : g.T 6 2 → False := g.input.2.2

private theorem launch (h : t = .Near ∨ t = .Six ∨ t = .Wide ∨ t = .Third) : Start f.R := by
  rcases h with rfl|rfl|rfl|rfl <;> exact f.input.1

theorem rise (h : t = .Near ∨ t = .Six ∨ t = .Wide ∨ t = .Third) : f.L 0 (-1) → False :=
  fun a => a (f.launch h).1

theorem zero (h : t = .Near ∨ t = .Six ∨ t = .Wide ∨ t = .Third) : f.Q 0 1 → False :=
  fun a => a (f.launch h).2

theorem short (g : Frame .Near) : g.Q 4 1 → g.Q 5 1 → g.Q 6 1 → False := by
  intro a b c
  obtain ⟨i,l,r,h⟩ := g.input.2.1
  rcases (by omega : i = 4 ∨ i = 5 ∨ i = 6) with rfl|rfl|rfl
  · exact a h
  · exact b h
  · exact c h

theorem deny (g : Frame .Near) (x y : ℤ) (h : (x = 0 ∨ x = -1) ∧ (y = 4 ∨ y = 5)) :
    g.L 2 3 → g.L 2 1 → g.L 0 2 → g.L 4 2 → g.T x 1 → g.T y 1 → False := by
  intro e w l r a b
  refine g.input.2.2.1 ⟨g.strict (by decide) e,g.strict (by decide) w,g.strict (by decide) l,
    g.strict (by decide) r,?_,?_⟩
  · rcases h.1 with rfl|rfl
    · exact .inl a
    · exact .inr a
  · rcases h.2 with rfl|rfl
    · exact .inl b
    · exact .inr b

theorem denyRev (g : Frame .Near) (x y : ℤ) (h : (x = 1 ∨ x = 0) ∧ (y = 5 ∨ y = 6)) :
    g.L 4 3 → g.L 2 3 → g.L 3 1 → g.L 3 5 → g.T x 1 → g.T y 1 → False := by
  intro e w l r a b
  have a' := (dual_center g.order.toLine (by decide : (1:ℤ) ≠ 0)).mpr a
  have b' := (dual_center g.order.toLine (by decide : (1:ℤ) ≠ 0)).mpr b
  refine g.input.2.2.2 ⟨g.strict (by decide) e,g.strict (by decide) w,g.strict (by decide) l,
    g.strict (by decide) r,?_,?_⟩
  · rcases h.1 with rfl|rfl
    · exact .inl a'
    · exact .inr a'
  · rcases h.2 with rfl|rfl
    · exact .inl b'
    · exact .inr b'

theorem six (g : Frame .Six) : g.Q 6 1 → False := fun a => a g.input.2

theorem medium (g : Frame .Wide) :
    g.Q 7 1 → g.Q 8 1 → g.Q 9 1 → g.Q 10 1 → g.Q 11 1 →
    g.Q 12 1 → g.Q 13 1 → g.Q 14 1 → g.Q 15 1 → g.Q 16 1 → False := by
  intro a b c d e f h j k l
  obtain ⟨i,u,v,r⟩ := g.input.2
  rcases (by omega : i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨
    i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a r
  · exact b r
  · exact c r
  · exact d r
  · exact e r
  · exact f r
  · exact h r
  · exact j r
  · exact k r
  · exact l r

theorem miss (g : Frame .Third) (x : ℤ) (h : -8 ≤ x ∧ x ≤ 7 ∧ x%3 = 1) :
    g.T x 3 → False := g.input.2 x h

end Frame
end Erdos195.Drum

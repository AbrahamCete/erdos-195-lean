import Erdos195.ShuttleStrip
import Erdos195.FerryChart

/-!
# A bounded two-way test for the crossing rectangle

The two lists of exterior sites are consecutive, not interspersed.
Only the internal short rows on A are used. In particular no condition
on four-term progressions within B occurs in the rectangle theorem.
-/

namespace Erdos195.Shuttle
open Erdos195.RayMerge Erdos195.Ferry

variable {A B : Ray} {R : ℕ → ℕ → Prop} {l : Lane}

/-- An admissible length and clearance for the translated strip. -/
structure Room (l : Lane) : Prop where
  size : 100 ≤ l.n
  space : 12*l.d ≤ l.y

theorem checks (l : Lane) (c : Clean A) : Checks (l.row A) l.n := by
  intro x g a _ _
  have h := l.site_grid (u := x) (w := g) (by omega)
  have k := l.site_grid (u := x+g) (w := g) (by omega)
  rw [show x+2*g = x+g+g by omega] at h
  rw [show x+g+2*g = x+g+g+g by omega] at k
  exact stops x g (c _ _ _ _ h k)

/-- Two opposed alternatives, at *different* exterior anchors. -/
theorem fork (w : Room l) (a : Function.Injective A) (p : Checks (l.row A) l.n) :
    (∃ u e, l.Band u ∧ 1 ≤ e ∧ e ≤ 12 ∧ Shot A (l.site u) (l.near e)) ∨
    (∃ u f, l.Band u ∧ f ≤ 72 ∧ Turn A (l.site u) (l.far f)) := by
  by_contra! h
  have t : Strip (l.row A) l.n := by
    refine ⟨w.size,fun u f i j k => l.rise a i (h.2 u f ⟨i,j⟩ k),?_⟩
    intro u e i j k m x y
    have d := (Nat.mul_le_mul_right l.d m).trans w.space
    unfold Lane.row at x y
    rw [l.site_past i d] at x y
    rw [l.site_end i d] at y
    exact h.1 u e ⟨i,j⟩ k m ⟨x,y⟩
  exact t.false p

/-- All test sites on A come after the first list on B and before
the second. This need not be true outside the specified strip. -/
def Between (R : ℕ → ℕ → Prop) (l : Lane) : Prop :=
  ∀ u, l.Band u →
    (∀ e, 1 ≤ e → e ≤ 12 → ¬ R (l.site u) (l.near e)) ∧
    (∀ f, f ≤ 72 → R (l.site u) (l.far f))

/-- The escape is a *matched* inversion with precisely the same step
on the two arms. In particular an earlier site is required on B in
the reflected band; merely putting the twelve sites first is not enough. -/
def Return (A B : Ray) (l : Lane) : Prop :=
  ∃ u f, l.Band u ∧ f ≤ 72 ∧ Turn A (l.site u) (l.far f) ∧ Turn B (l.far f) (l.site u)

theorem matched (w : Room l) (a : Function.Injective A) (b : Function.Injective B)
    (p : Checks (l.row A) l.n) (h : RayMerge.Path A B R) (t : Between R l) :
    Return A B l := by
  rcases fork w a p with ⟨u,e,g,i,j,r⟩ | ⟨u,f,g,i,r⟩
  · exact False.elim ((t u g).1 e i j (h.yes (r.ahead B)))
  refine ⟨u,f,g,i,r,lt_of_le_of_ne (le_of_not_gt ?_) (b.ne (by omega))⟩
  intro v
  exact h.no (Push.ahead ⟨v,r⟩) ((t u g).2 f i)

/-- Independent rank brackets, witnessed by two existing direct demands.
No comparison between the A and B clocks is made. -/
structure Bracket (A B : Ray) (l : Lane) (x x' y y' : ℕ) : Prop where
  enter : Ahead B A y x
  leave : Ahead A B x' y'
  low : ∀ u, l.Band u → A x ≤ A (l.site u)
  high : ∀ u, l.Band u → A (l.site u) ≤ A x'
  left : ∀ e, 1 ≤ e → e ≤ 12 → B (l.near e) ≤ B y
  right : ∀ f, f ≤ 72 → B y' ≤ B (l.far f)

variable {x x' y y' : ℕ}

theorem Bracket.between (t : Bracket A B l x x' y y') (h : RayMerge.Path A B R) :
    Between R l := by
  intro u g
  exact ⟨fun e i j r => h.no t.enter (h.mono r (t.low u g) (t.left e i j)),
    fun f i => h.mono (h.yes t.leave) (t.high u g) (t.right f i)⟩

/-- Force an actual crossing, not just a break in a proposed merge.
The added arrow uses the specified strip; one of the original two
arrows supplies the other side. The two conclusions record both weak
rank inequalities. -/
theorem rectangle (w : Room l) (a : Function.Injective A) (c : Clean A)
    (t : Bracket A B l x x' y y')
    (r : ∀ u f, l.Band u → f ≤ 72 → B (l.far f) < B (l.y+(u+2*f)*l.d)) :
    (∃ u e, l.Band u ∧ 1 ≤ e ∧ e ≤ 12 ∧
      A x ≤ A (l.site u) ∧ B (l.near e) ≤ B y ∧
      Ahead A B (l.site u) (l.near e) ∧ Ahead B A y x) ∨
    (∃ u f, l.Band u ∧ f ≤ 72 ∧
      A (l.site u) ≤ A x' ∧ B y' ≤ B (l.far f) ∧
      Ahead A B x' y' ∧ Ahead B A (l.far f) (l.site u)) := by
  rcases fork w a (checks l c) with ⟨u,e,g,i,j,s⟩ | ⟨u,f,g,i,s⟩
  · exact .inl ⟨u,e,g,i,j,t.low u g,t.left e i j,s.ahead B,t.enter⟩
  have v := r u f g i
  rw [← l.mirror g.1] at v
  exact .inr ⟨u,f,g,i,t.high u g,t.right f i,t.leave,Push.ahead ⟨v,s⟩⟩

theorem cross (w : Room l) (a : Function.Injective A) (c : Clean A)
    (t : Bracket A B l x x' y y')
    (r : ∀ u f, l.Band u → f ≤ 72 → B (l.far f) < B (l.y+(u+2*f)*l.d)) :
    ¬ NoCross A B := by
  intro h
  rcases rectangle w a c t r with ⟨_,_,_,_,_,v,b,g,k⟩ | ⟨_,_,_,_,v,b,g,k⟩ <;>
    exact h _ _ _ _ v b g k

end Erdos195.Shuttle

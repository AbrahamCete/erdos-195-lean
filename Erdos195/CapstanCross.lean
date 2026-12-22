import Erdos195.CapstanBudget

/-!
# An outward rectangle from a single entry demand

Only one point on B must be on the early side. Even the late
comparisons need only hold off a small exceptional set.
-/

namespace Erdos195.Capstan
open Erdos195.RayMerge Erdos195.Ferry Finset

variable {l : Lane} {A B : Ray} {K L : ℕ} {F : Finset ℕ}

theorem lane_stop (l : Lane) (c : Clean A) : Stop (l.row A) l.n := by
  intro u g a _
  have j := l.site_grid (u := u) (w := g) a
  have v := l.site_grid (u := u+g) (w := g) (by omega)
  rw [show u+2*g = u+g+g by omega] at j
  rw [show u+g+2*g = u+g+g+g by omega] at v
  exact c _ _ _ _ j v

theorem lane_quiet (r : ∀ u, l.Band u → ¬ Shot A (l.site u) l.y) :
    Quiet (l.row A) l.n := by
  intro u i j a b
  apply r u ⟨i,j⟩
  have v := l.site_next (f := 0) i
  have w := l.site_last (f := 0) i
  simp only [Lane.far,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at v w
  unfold Lane.row at a b
  rw [v] at a
  rw [v,w] at b
  exact ⟨a,b⟩

theorem contact (a : Function.Injective A) (c : Clean A) (d : 54*K ≤ l.n)
    (w : L+17*F.card < K) :
    (∃ u, l.Band u ∧ Shot A (l.site u) l.y) ∨
    ∃ f, L < f ∧ f ≤ 81*K ∧ f ∉ F ∧
      ∃ u, l.Band u ∧ Turn A (l.site u) (l.far f) := by
  by_contra! h
  apply w.not_ge
  apply budget (lane_quiet h.1) (lane_stop l c) d F
  intro f i j k u p q
  exact l.rise a p (h.2 f i j k u ⟨p,q⟩)

/-- The extracted crossing keeps one of the proposed direct arrows.
The other arrow is either a shot to the single base, or a push from
one of the admissible offsets. -/
theorem rectangle {x x' y y' : ℕ}
    (a : Function.Injective A) (c : Clean A) (d : 54*K ≤ l.n)
    (w : L+17*F.card < K)
    (enter : Ahead B A y x) (early : B l.y ≤ B y)
    (low : ∀ u, l.Band u → A x ≤ A (l.site u))
    (leave : Ahead A B x' y')
    (high : ∀ u, l.Band u → A (l.site u) ≤ A x')
    (late : ∀ f, L < f → f ≤ 81*K → f ∉ F → B y' ≤ B (l.far f))
    (clear : ∀ f, L < f → f ≤ 81*K → f ∉ F →
      ∀ u, l.Band u → B (l.far f) < B (l.far (u+2*f))) :
    (∃ u, l.Band u ∧ A x ≤ A (l.site u) ∧ B l.y ≤ B y ∧
      Ahead A B (l.site u) l.y ∧ Ahead B A y x) ∨
    (∃ f, L < f ∧ f ≤ 81*K ∧ f ∉ F ∧ ∃ u, l.Band u ∧
      A (l.site u) ≤ A x' ∧ B y' ≤ B (l.far f) ∧
      Ahead A B x' y' ∧ Ahead B A (l.far f) (l.site u)) := by
  rcases contact a c d w with ⟨u,i,t⟩ | ⟨f,i,j,r,u,v,t⟩
  · exact .inl ⟨u,i,low u i,early,t.ahead B,enter⟩
  refine .inr ⟨f,i,j,r,u,v,high u v,late f i j r,leave,Push.ahead ⟨?_,t⟩⟩
  rw [l.mirror v.1]
  exact clear f i j r u v

/-- Count the offsets whose entire turn set must be paid for on the
other arm. A different offset may fail the proposed rank bracket
instead. -/
theorem path {R : ℕ → ℕ → Prop} (a : Function.Injective A) (c : Clean A)
    (h : RayMerge.Path A B R) (d : 54*K ≤ l.n)
    (early : ∀ u, l.Band u → ¬ R (l.site u) l.y)
    (late : ∀ f, L < f → f ≤ 81*K → f ∉ F →
      ∀ u, l.Band u → R (l.site u) (l.far f))
    (clear : ∀ f, L < f → f ≤ 81*K → f ∉ F →
      ∀ u, l.Band u → B (l.far f) < B (l.far (u+2*f))) :
    K ≤ L + 17*F.card := by
  by_contra! w
  rcases contact a c d w with ⟨u,i,t⟩ | ⟨f,i,j,r,u,v,t⟩
  · exact early u i (h.yes (t.ahead B))
  refine h.no (Push.ahead ⟨?_,t⟩) (late f i j r u v)
  rw [l.mirror v.1]
  exact clear f i j r u v

end Erdos195.Capstan

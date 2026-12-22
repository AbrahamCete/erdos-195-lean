import Erdos195.CapstanHoles
import Erdos195.CapstanCross

/-!
# Literal rectangles with a separate defect set on each track

Different inequalities may be backed by different demands. Only the
indicated sites have to satisfy the requirements.
-/

namespace Erdos195.Capstan
open Erdos195.RayMerge Erdos195.Ferry Finset

variable {l : Lane} {A B : Ray} {K : ℕ} {U F V : Finset ℕ}

def Trial (l : Lane) (K : ℕ) (U F V : Finset ℕ) (u f : ℕ) : Prop :=
  l.Band u ∧ u ∉ U ∧ K < f ∧ f ≤ 162*K ∧ f ∉ F ∧ u+2*f ∉ V

theorem pierce (a : Function.Injective A) (c : Clean A) (d : 108*K ≤ l.n)
    (w : 36*U.card + 17*F.card + 59*V.card < K) :
    (∃ u, l.Band u ∧ u ∉ U ∧ Shot A (l.site u) l.y) ∨
    ∃ u f, Trial l K U F V u f ∧ Turn A (l.site u) (l.far f) := by
  by_contra! h
  suffices v : Drive (l.row A) l.n K U F V from w.not_ge (v.price d)
  refine ⟨lane_stop l c,?_,?_⟩
  · intro u i j k p q
    apply h.1 u ⟨i,j⟩ k
    have m := l.site_next (f := 0) i
    have r := l.site_last (f := 0) i
    simp only [Lane.far,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at m r
    unfold Lane.row at p q
    rw [m] at p
    rw [m,r] at q
    exact ⟨p,q⟩
  intro u f i j k m p q r
  exact l.rise a i (h.2 u f ⟨⟨i,j⟩,p,k,m,q,r⟩)

theorem direct (a : Function.Injective A) (c : Clean A) (d : 108*K ≤ l.n)
    (w : 36*U.card + 17*F.card + 59*V.card < K)
    (entry : ∀ u, l.Band u → u ∉ U → Demand B A l.y (l.site u))
    (exit : ∀ u f, Trial l K U F V u f → Demand A B (l.site u) (l.far f))
    (clear : ∀ u f, Trial l K U F V u f → B (l.far f) < B (l.far (u+2*f))) :
    ∃ x x' y y', A x ≤ A x' ∧ B y ≤ B y' ∧ Ahead A B x' y ∧ Ahead B A y' x ∧
      ((∃ u, l.Band u ∧ u ∉ U ∧ x' = l.site u ∧ y = l.y) ∨
        ∃ u f, Trial l K U F V u f ∧ x = l.site u ∧ y' = l.far f) := by
  rcases pierce a c d w with ⟨u,i,j,t⟩ | ⟨u,f,g,t⟩
  · obtain ⟨y,x,r,s,b⟩ := entry u i j
    exact ⟨_,_,_,_,s,r,t.ahead B,b,.inl ⟨u,i,j,rfl,rfl⟩⟩
  obtain ⟨x,y,r,s,b⟩ := exit u f g
  have v := clear u f g
  rw [← show 2*l.far f+l.site u+1 = l.far (u+2*f) from l.mirror g.1.1] at v
  exact ⟨_,_,_,_,r,s,b,Push.ahead ⟨v,t⟩,.inr ⟨u,f,g,rfl,rfl⟩⟩

end Erdos195.Capstan

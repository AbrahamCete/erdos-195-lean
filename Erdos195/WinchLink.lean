import Erdos195.WinchContact

/-!
# Feeding each real mixed demand into the opposite orientation

A step is never decreased or replaced by an incommensurable step.
The earlier partner of the target serves as the second start. This
works at the *exact rank of the target*, or any later independent cut.
-/

namespace Erdos195.Winch
open Erdos195.RayMerge Erdos195.Ferry

/-- A hook without the metadata of its originating cut. -/
structure Tooth (B A : Ray) (j x : ℕ) : Prop where
  lower : 3*(j+1) ≤ 7*x
  upper : x ≤ 624*(j+1)
  push : Push B A j x

variable {A B : Ray} {z g T j x s t : ℕ}

theorem Hook.tooth (h : Hook B A z g T j x) :
    Tooth B A j x := ⟨h.lower,h.upper,h.push⟩

theorem Tooth.launch (h : Tooth B A j x) : Span x (x+j+1) := by
  have := h.lower
  exact ⟨by omega,by omega,by omega⟩

theorem Tooth.ready (h : Tooth B A j x) :
    A (x+(x+j+1)) < A x := by
  rw [show x+(x+j+1) = 2*x+j+1 by omega]
  exact h.push.2

/-- This records the actual cross-arm inequalities that would be
sufficient to close the two consecutive pushes into a rectangle. -/
structure Link (B A : Ray) (j x T s t : ℕ) : Prop where
  hook : Hook A B x (x+j+1) T s t
  source : x ≤ s
  target : j+(x+j+1) ≤ t
  land : x+j+1 ∣ t-j
  grow : 2*(x+j+1) ≤ t+s+1

theorem Tooth.link (h : Tooth B A j x) (a : Function.Injective A)
    (b : Function.Injective B) (c : Clean B) (w : A x ≤ T) :
    ∃ s t, Link B A j x T s t := by
  obtain ⟨y,d,e⟩ := fence a h.launch w (h.ready.le.trans w)
  obtain ⟨s,t,_,_,_,l,u⟩ := e.hit b c
  have v := e.span.left
  have r := Nat.le_of_dvd e.span.pos e.mesh
  have m := h.lower
  have i : x ≤ s := u.start
  have z : j < t := by omega
  have k := Nat.dvd_sub u.mesh u.track
  rw [show t+s+1-(s-x) = x+j+1+(t-j) by omega] at k
  have k' := (Nat.dvd_add_right (dvd_refl _)).mp k
  have := Nat.le_of_dvd (show 0 < t-j by omega) k'
  exact ⟨s,t,u,i,by omega,k',by omega⟩

/-- The new source is no later than the previous target; the other
endpoint of its rising edge is strictly later. -/
theorem Tooth.tight (h : Tooth B A j x) (a : Function.Injective A)
    (b : Function.Injective B) (c : Clean B) :
    ∃ s t, Link B A j x (A x) s t ∧ A s ≤ A x ∧ A x < A (s+(t+s+1)) := by
  obtain ⟨s,t,l⟩ := h.link a b c le_rfl
  refine ⟨s,t,l,l.hook.old,?_⟩
  rw [show s+(t+s+1) = 2*s+t+1 by omega]
  exact l.hook.fresh

theorem Link.rectangle (l : Link B A j x T s t) (h : Tooth B A j x)
    (i : A x ≤ A s) (k : B t ≤ B j) :
    ∃ u v w z, A u ≤ A v ∧ B w ≤ B z ∧ Ahead A B v w ∧ Ahead B A z u :=
  ⟨x,s,t,j,i,k,l.hook.ahead,h.push.ahead⟩

theorem Link.align (l : Link B A j x T s t) (h : Tooth B A j x)
    (w : NoCross A B) : A s < A x ∨ B j < B t := by
  by_contra! e
  exact w _ _ _ _ e.1 e.2 l.hook.ahead h.push.ahead

end Erdos195.Winch

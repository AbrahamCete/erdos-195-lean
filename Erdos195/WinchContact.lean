import Erdos195.WinchFence

/-!
# Comparable mixed demands straddling a prescribed rank cut

No time cut on A is required. The B straddle holds at *every* cut
after two starts, independent of anything happening on A.
-/

namespace Erdos195.Winch
open Erdos195.RayMerge Erdos195.Ferry

/-- A direct mixed demand of step x+j+1 with angular and mesh control.
Both B times are compared to the prescribed threshold T. -/
structure Hook (B A : Ray) (z g T j x : ℕ) : Prop where
  start : z ≤ j
  track : g ∣ j-z
  route : Route g (x+j+1)
  lower : 3*(j+1) ≤ 7*x
  upper : x ≤ 624*(j+1)
  old : B j ≤ T
  fresh : T < B (2*j+x+1)
  turn : Turn A x j

variable {A B : Ray} {z g T y d j x : ℕ}

theorem Hook.mesh (e : Hook B A z g T j x) : g ∣ x+j+1 := e.route.1

theorem Hook.push (e : Hook B A z g T j x) :
    Push B A j x := ⟨e.old.trans_lt e.fresh,e.turn⟩

theorem Hook.ahead (e : Hook B A z g T j x) : Ahead B A j x := e.push.ahead

/-- A chosen fence gives an actual demand. The target x scales with
the larger end of the fence, not only the endpoint used by the demand. -/
theorem Fence.hit (e : Fence B z g T y d) (a : Function.Injective A) (c : Clean A) :
    ∃ j x, (j = y ∨ j = y+d) ∧ 3*(y+d+1) ≤ 7*x ∧ x+(y+1) ≤ 25*d ∧ 2*d ≤ x+(y+1) ∧
      Hook B A z g T j x := by
  obtain ⟨t,i,v,h⟩ := e.span.rupture a c
  let j := e.span.lane.far i
  let x := e.span.lane.site t
  obtain ⟨m,l,r,w,s,n,q⟩ := e.span.sites v
  change j = y ∨ j = y+d at m
  change 3*(y+d+1) ≤ 7*x at l
  change x+(y+1) ≤ 25*d at r
  change y+2*d ≤ 2*j+x+1 at s
  change 2*j+x+1 ≤ y+26*d at n
  change d ∣ x+j+1 at q
  have g' := e.route.trans (Route.interval e.span.pos q (by omega) (by omega))
  have o : d ∣ j-y := by
    rcases m with w|w
    · simp [w]
    rw [w,Nat.add_sub_cancel_left]
  have u := e.start
  have v' := e.span.right
  refine ⟨j,x,m,l,r,w,by omega,?_,g',by omega,by omega,?_,e.bare _ s n ?_,h⟩
  · rw [show j-z = j-y+(y-z) by omega]
    exact Nat.dvd_add (dvd_trans e.mesh o) e.track
  · rcases m with w|w
    · rw [w]; exact e.inner
    rw [w]; exact e.outer
  rw [show 2*j+x+1-y = x+j+1+(j-y) by omega]
  exact Nat.dvd_add q o

theorem contact (a : Function.Injective A) (b : Function.Injective B)
    (c : Clean A) (p : Span z g) (i : B z ≤ T) (j : B (z+g) ≤ T) :
    ∃ y x, Hook B A z g T y x := by
  obtain ⟨_,_,f⟩ := fence b p i j
  obtain ⟨y,x,_,_,_,_,v⟩ := f.hit a c
  exact ⟨y,x,v⟩

theorem from_pair (a : Function.Injective A) (b : Function.Injective B)
    (c : Clean A) (p : Span z g) :
    ∃ y x, Hook B A z g (max (B z) (B (z+g))) y x :=
  contact a b c p (le_max_left _ _) (le_max_right _ _)

end Erdos195.Winch

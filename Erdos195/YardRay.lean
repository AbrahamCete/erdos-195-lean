import Erdos195.YardLock

/-! # Above three on each ray separately, not merely jointly -/

namespace Erdos195.Yard
open Erdos195.Helm Erdos195.Spar Erdos195.RayMerge

variable {A B : Ray}

/-- No restriction at all on internal progressions in B. On A only the
forward four exclusion is needed. The two kinds of arrow used are 1+3
from A to B and 2+2 from B to A. -/
theorem ray (a : Function.Injective A) (b : Function.Injective B) (c : OneWay A)
    (h : NoCross A B) (K T : ℕ) :
    ∃ x y : ℕ, T ≤ x ∧ Wide K x y ∧ A y < A x := by
  by_contra! no
  have g : Open (K+1) T A := by
    intro x y l e
    have d : Wide K x y := ⟨e.1,e.2.1,lt_of_le_of_lt (by gcongr;omega) e.2.2⟩
    exact lt_of_le_of_ne (no x y l d) (a.ne (by have := d.2.1;omega))
  have port : Port (2*3^(32*(K+1))) (16*(K+1)+T+1) A B :=
    ⟨by positivity,c,a,b,g.far (by omega),h⟩
  exact g.lock (by omega) a port.moor

/-- The other direction uses only finite predecessors, not AP avoidance. -/
theorem rise (a : Function.Injective A) (K T : ℕ) :
    ∃ x y : ℕ, T ≤ x ∧ Wide K x y ∧ A x < A y := by
  classical
  have v : ∃ t : ℕ, ∃ s : ℕ, T+K+1 ≤ s ∧ A s = t := ⟨_,_,le_rfl,rfl⟩
  obtain ⟨s,g,c⟩ := Nat.find_spec v
  refine ⟨s,3*s+1,by omega,⟨by omega,by omega,by simp;omega⟩,
    lt_of_le_of_ne ?_ (a.ne (by omega))⟩
  rw [c]
  exact Nat.find_min' v ⟨3*s+1,by omega,rfl⟩

/-- The aperture and the lower bound may be prescribed independently. -/
theorem signs (a : Function.Injective A) (b : Function.Injective B)
    (c : RayMerge.Clean A) (h : NoCross A B) (K T : ℕ) (s : Bool) :
    ∃ x y : ℕ, T ≤ x ∧ Wide K x y ∧ Keel.Sign s (A x) (A y) := by
  cases s
  · exact ray a b (oneWay c) h K T
  exact rise a K T

end Erdos195.Yard

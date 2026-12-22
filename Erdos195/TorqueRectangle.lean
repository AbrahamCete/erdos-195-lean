import Erdos195.TorqueTransfer

/-!
# A literal rectangle criterion at independent sealed cuts

The positive test needs at most three old sources and twenty-five
possible step multipliers per source. Its false alternative is the
original crossing rectangle, with no change of rays.
-/

namespace Erdos195.Torque
open RayMerge Ferry Sprocket

def Fires (A B : Ray) (U T : ℕ) (y : ℤ) (d : ℕ) : Prop :=
  ∃ (j x : ℕ) (i : ℤ), i.natAbs ≤ 1 ∧ (j:ℤ) = d*i+y ∧
    d ∣ j+x+1 ∧ 2*d ≤ j+x+1 ∧ j+x+1 ≤ 26*d ∧
    A j ≤ U ∧ T < B x ∧ U < A (2*j+x+1) ∧ Push A B j x

variable {A B : Ray} {U T g r d : ℕ} {y : ℤ} {e : Edge}

theorem Catch.fires (c : Catch A B U T g r y d e) (u : Facing e) :
    Fires A B U T y d ∨ Fires B A T U (-1-y) d := by
  obtain ⟨i,l,a⟩ := c.start
  have o := c.old
  have f := c.fresh
  have m := c.mirror
  have b := c.earlier
  unfold Facing at u
  rcases c.direction with ⟨p,q,z⟩|⟨p,q,z⟩
  · let j := e.1.toNat
    let x := (-1-(e.1-e.2)).toNat
    have I : e.1 = j := by unfold j; omega
    have J : e.1-e.2 = -1-x := by unfold x; omega
    have M : e.1+e.2 = ↑(2*j+x+1) := by omega
    have W : j+x+1 = e.2.natAbs := by omega
    rw [I,past_right] at o
    rw [J,past_left] at f
    rw [M,past_right] at m
    rw [show e.1-2*e.2 = -1-↑(2*x+j+1) by omega,J] at b
    change left (RayMerge.sum A B) (2*x+j+1) < left (RayMerge.sum A B) x at b
    rw [sum_left] at b
    exact .inl ⟨j,x,i,l,I.symm.trans a,W.symm ▸ c.mesh,W.symm ▸ c.low,W.symm ▸ c.high,
      o,lt_of_not_ge f,lt_of_not_ge m,o.trans_lt (lt_of_not_ge m),b⟩
  let j := (-1-e.1).toNat
  let x := (e.1-e.2).toNat
  have I : e.1 = -1-j := by unfold j; omega
  have J : e.1-e.2 = x := by unfold x; omega
  have M : e.1+e.2 = -1-↑(2*j+x+1) := by omega
  have W : j+x+1 = e.2.natAbs := by omega
  rw [I,past_left] at o
  rw [J,past_right] at f
  rw [M,past_left] at m
  rw [show e.1-2*e.2 = ↑(2*x+j+1) by omega,J] at b
  change right (RayMerge.sum A B) (2*x+j+1) < right (RayMerge.sum A B) x at b
  rw [sum_right] at b
  exact .inr ⟨j,x,-i,by simpa,by rw [mul_neg]; omega,W.symm ▸ c.mesh,W.symm ▸ c.low,
    W.symm ▸ c.high,o,lt_of_not_ge f,lt_of_not_ge m,o.trans_lt (lt_of_not_ge m),b⟩

theorem rectangle (a : Function.Injective A) (b : Function.Injective B) (c : Clean A) (f : Clean B)
    (s : Sealed A B U T) (t : Sealed B A T U)
    (l : r < g) (v : Site (-1-r) g y d) (m : Ridge A B U T y d)
    (x : ¬ Fires A B U T y d) (z : ¬ Fires B A T U (-1-y) d) :
    ∃ i j k w, A i ≤ A j ∧ B k ≤ B w ∧ Ahead A B j k ∧ Ahead B A w i := by
  by_contra h
  have n : NoCross A B := fun i j k w q r o p => h ⟨i,j,k,w,q,r,o,p⟩
  obtain ⟨_,_,_,_,_,_,u,e⟩ := stitch a b c f s t n l v m
  exact (u.fires e).elim x z

end Erdos195.Torque

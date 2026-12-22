import Erdos195.HelmRung

/-! # A three-column jump over one lower rung -/

namespace Erdos195.Helm
open Erdos195.Keel Erdos195.Mast Erdos195.RayMerge

variable {A : Ray} {M m i V t d : ℕ}

theorem Leap.move (f : OneWay A) (a : Function.Injective A)
    (u : Far M 1 A) (p : 0 < M) (hi : i < m)
    (hd : 0 < d) (cost : 6*M*d < t)
    (l : Leap A m V i t) (h : Leap A m V i (t-d))
    (rise : A (rung 2 m i*(t+3*d)) < A (point m i (t+3*d))) :
    A (point m i t) < A (point m i (t+3*d)) := by
  let v := rung 2 m i
  have vp : 0 < v := rung.pos (by decide) _ _
  have small : 6*d < t :=
    lt_of_le_of_lt (by rw [mul_right_comm];exact Nat.le_mul_of_pos_right _ p) cost
  have old := u (x := v*(6*d)) (y := v*(t+3*d)) (by change 0 < _;positivity)
    (by rw [show M*(v*(6*d))=v*(6*M*d) by ring];gcongr;omega)
  have last : A (point m i t) < A (3*v*(t-d)) := by
    have q := l.1.trans_le h.2
    rwa [point_next hi] at q
  refine lt_trans ?_ rise
  have p1 : v*(6*d) < v*(t+3*d) := by gcongr;omega
  have p2 : v*(6*d)+point m i t = 2*(v*(t+3*d)) := by
    unfold point v;ring
  have p3 : v*(t+3*d)+3*v*(t-d) = 2*point m i t := by
    rw [Nat.mul_sub]
    have w : 3*v*d ≤ 3*v*t := by gcongr;omega
    unfold point
    change v*(t+3*d)+(3*v*t-3*v*d) = 2*(2*v*t)
    have e : v*(t+3*d)+3*v*t=2*(2*v*t)+3*v*d := by ring
    omega
  apply lt_of_le_of_ne (le_of_not_gt fun q => f (by positivity) p1 p2 p3 old q last)
  exact a.ne (by omega)

end Erdos195.Helm

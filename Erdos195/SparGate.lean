import Erdos195.SparLine

/-! # Starting a doubling ladder on the opposite side of the origin -/

namespace Erdos195.Spar
open Erdos195.Keel Erdos195.Mast Erdos195.Boom

/-- Crucially, no internal AP exclusion is imposed on the order. -/
structure Gate (M H : ℕ) (r : ℕ → ℕ → Prop) : Prop where
  pos : 0 < M
  line : Track r
  close : Safe M H r
  far : Sorted M H r
  cross : Quiet M H r

variable {M H t u e : ℕ} {r : ℕ → ℕ → Prop}

theorem Gate.fall (f : Gate M H r) (ht : M+1 ≤ t) (cap : 3*t ≤ H)
    (q : Rises (axis r) t) : axis r (3*t) (2*t) := by
  have p := f.pos
  have a := axis_order f.line
  apply (a.total (show 2*t ≠ 3*t by omega)).resolve_left
  intro b
  unfold Rises at q
  rw [axis_iff (by omega) (by omega)] at q b
  apply f.cross (x := t-1) (y := 1) (by decide) (by omega) (by omega)
  unfold Threat
  rw [show t-1+(t-1+1)=2*t-1 by omega,show t-1+2*(t-1+1)=3*t-1 by omega]
  exact ⟨q,b⟩

/-- Move a rise to every sufficiently close step above three times the
current step, or exhibit a genuine mixed threat. -/
theorem Gate.carry (f : Gate M H r) (debt : 8*M*(e+1) ≤ t)
    (link : u=3*t+e) (cap : 2*u ≤ H) (q : Rises (axis r) t) :
    Rises (axis r) u := by
  have p := f.pos
  have d := Nat.le_mul_of_pos_left (e+1) p
  rw [mul_assoc,mul_add M,mul_one] at debt
  rw [mul_add,mul_one] at d
  have w := f.fall (by omega) (by omega) q
  have short : r (t-e-1) (3*t-1) := by
    refine f.close ⟨by omega,by omega,?_⟩ (by omega)
    rw [show 3*t-1-3*(t-e-1)=2+3*e by omega,mul_add,mul_left_comm M 3]
    omega
  have long : r (2*t-1) (2*u-1) := by
    refine f.close ⟨by omega,by omega,?_⟩ (by omega)
    rw [show 2*u-1-3*(2*t-1)=2+2*e by omega,mul_add,mul_left_comm M 2]
    omega
  rw [axis_iff (by omega) (by omega)] at w
  have before := f.line.trans short w
  unfold Rises
  rw [axis_iff (by omega) (by omega)]
  refine f.line.trans ?_ long
  apply (f.line.total (show 2*t-1 ≠ u-1 by omega)).resolve_left
  intro v
  apply f.cross (x := t-e-1) (y := 1+2*e) (by omega)
    (by rw [mul_add,mul_one,mul_left_comm];omega) (by omega)
  unfold Threat
  rw [show t-e-1+(t-e-1+(1+2*e))=2*t-1 by omega,
      show t-e-1+2*(t-e-1+(1+2*e))=u-1 by omega]
  exact ⟨before,v⟩

end Erdos195.Spar

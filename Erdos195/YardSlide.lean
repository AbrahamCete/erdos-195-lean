import Erdos195.YardCrash

/-! # A two-anchor transfer on a single, unrestricted positive ray -/

namespace Erdos195.Yard
open Erdos195.Helm Erdos195.Spar Erdos195.RayMerge

variable {A : Ray} {K T L Z t e : ℕ}

theorem fall (old : Rest A 0 L) (age : L < t) (v : Lift A t) :
    clock A (3*t) ≤ clock A (2*t) := by
  apply le_of_not_gt
  intro b
  apply old (t-1) (by omega)
  unfold Threat
  rw [show t-1+(t-1+(1+2*0))=2*t-1 by omega,
      show t-1+2*(t-1+(1+2*0))=3*t-1 by omega]
  exact ⟨v,b⟩

theorem Open.slide (g : Open K T A) (p : 0 < K) (old : Rest A 0 L)
    (age : L < t) (w : Rest A e Z) (pay : Z+e < t)
    (cost : 8*K*(e+1)+T ≤ t) (v : Lift A t) : Lift A (3*t+e) := by
  have ep := Nat.le_mul_of_pos_left (e+1) p
  rw [mul_assoc,mul_add,mul_one] at cost
  rw [mul_add,mul_one] at ep
  have a : clock A (t-e) < clock A (3*t) := by
    have d := g.step p (show T < t-e by omega) (w := 3*e)
      (by rw [mul_add,mul_comm K 3,mul_left_comm K 3];omega)
    rwa [show 3*(t-e)+3*e=3*t by omega] at d
  have b : clock A (2*t) < clock A (2*(3*t+e)) := by
    have d := g.step p (show T < 2*t by omega) (w := 2*e)
      (by rw [mul_add,mul_comm K 3,mul_left_comm K 2];omega)
    rwa [show 3*(2*t)+2*e=2*(3*t+e) by omega] at d
  refine lt_of_le_of_lt (le_of_not_gt ?_) b
  intro q
  apply w (t-e-1) (by omega)
  unfold Threat
  rw [show t-e-1+(t-e-1+(1+2*e))=2*t-1 by omega,
      show t-e-1+2*(t-e-1+(1+2*e))=3*t+e-1 by omega]
  exact ⟨a.trans_le (fall old age v),q⟩

end Erdos195.Yard

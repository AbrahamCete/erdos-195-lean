import Erdos195.BoomDrive

/-! # A product of forks produces a reverse three-halves ladder -/

namespace Erdos195.Boom
open Erdos195.Keel Erdos195.Mast

variable {M H L E t m : ℕ} {r : ℕ → ℕ → Prop}

theorem Drive.ladder (f : Drive L E M H r) (ht : 0 < t)
    (div : L ∣ t) (b : Rises r t) (cap : 3*(t*(3*E)^m) ≤ H) :
    Rises r (t*(3*E)^m) ∧ r (3*(t*(3*E)^m)) (2*(t*(2*E)^m)) := by
  have p := f.rate
  induction m generalizing t with
  | zero =>
    simp only [pow_zero,mul_one] at cap ⊢
    exact ⟨b,f.fall (Nat.le_of_dvd ht div) cap b⟩
  | succ m ih =>
    rw [pow_succ',←mul_assoc t (3*E)] at cap
    have le : t*(3*E) ≤ t*(3*E)*(3*E)^m := Nat.le_mul_of_pos_right _ (by positivity)
    obtain ⟨u,v⟩ := f.fork ht div b (by omega)
    have up := (ih (by positivity) (dvd_mul_of_dvd_left div _) v cap).1
    have cap' : 3*(t*(2*E)*(3*E)^m) ≤ H := by
      exact le_trans (by gcongr;omega) cap
    have down := (ih (by positivity) (dvd_mul_of_dvd_left div _) u cap').2
    have z := f.fall ((Nat.le_of_dvd ht div).trans
      ((Nat.le_mul_of_pos_right t (by positivity)).trans le)) cap up
    rw [show 2*(t*(3*E)*(3*E)^m)=3*(t*(2*E)*(3*E)^m) by ring] at z
    rw [pow_succ',pow_succ' (2*E),←mul_assoc t (3*E),←mul_assoc t (2*E)]
    exact ⟨up,f.chart.trans z down⟩

end Erdos195.Boom

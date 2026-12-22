import Erdos195.BillowShift

/-!
# Two losses on a short subrow force an outward triple

Only the ban on inward fours is used, not the ban on outward fours.
Keep the step factor and the location on the witnessing sublattice.
-/

namespace Erdos195.Billow

open Outward Direction

variable {p : Ranking} {x h m j T : ℕ}

def Sounds (p : Ranking) (x h m : ℕ) :=
  ∃ i q : ℤ, -262144*(m:ℤ) ≤ i ∧ 0 < q ∧ i+2*q ≤ 262144*(m:ℤ) ∧
    p (x+h*i) < p (x+h*(i+q)) ∧ p (x+h*(i+q)) < p (x+h*(i+2*q))

private theorem band (hp : Function.Injective p) (against : Against p)
    (hh : 0 < h) (hx : 262144*m*h ≤ x) (no : ¬ Sounds p x h m) :
    Broad (fun u v : ℤ => p (x+h*v) < p (x+h*u)) (↑(2*m)) := by
  have hh' : (0:ℤ) < h := by omega
  have bottom (u : ℤ) (hu : -262144*(m:ℤ) ≤ u) : 0 ≤ (x:ℤ)+h*u := by
    have e : (262144:ℤ)*m*h ≤ x := by exact_mod_cast hx
    nlinarith only [e,mul_le_mul_of_nonneg_left hu hh'.le]
  refine ⟨⟨fun f => not_lt_of_gt f,fun f g => g.trans f,?_⟩,?_,?_⟩
  · intro u v uv
    apply lt_or_gt_of_ne
    apply hp.ne
    intro e
    exact uv (mul_left_cancel₀ hh'.ne' (add_left_cancel e.symm))
  · intro u q lo hq hi e f
    exact no ⟨u,q,by omega,hq,by omega,f,e⟩
  · intro u q lo hq _ e f g
    apply against (x+h*u) (h*q) (bottom u (by omega)) (mul_pos hh' hq)
    · convert g using 2 <;> ring
    · convert f using 2 <;> ring
    · convert e using 2; ring

/-- Two sites on a common subrow, each old and with a late translate. -/
theorem sounds (hp : Function.Injective p) (against : Against p)
    (hh : 0 < h) (hx : 262144*m*h ≤ x) (hm : m = 2^j)
    {i : ℕ} (hi : 0 < i) (hi' : i < m)
    (a : p x < T) (b : T ≤ p (↑(x+m*h))) (c : p (↑(x+i*h)) < T)
    (d : T ≤ p (↑(x+i*h+m*h))) : Sounds p x h m := by
  by_contra no
  have w := band hp against hh hx no
  have rise : p x < p (↑(x+i*h)) ∨ p (↑(x+i*h)) < p x :=
    lt_or_gt_of_ne (hp.ne (by have := Nat.mul_pos hi hh; omega))
  rcases rise with e|e
  · have g := slide w hm (i := i) (j := 0)
      (by omega) (by omega) le_rfl (by omega)
      (by simpa only [mul_zero,add_zero,Nat.cast_add,Nat.cast_mul,mul_comm (i:ℤ)] using e)
    simp only [zero_add] at g
    have v : p (↑(x+m*h)) < p (↑(x+i*h)) := by
      simpa only [Nat.cast_add,Nat.cast_mul,mul_comm (h:ℤ)] using g
    exact not_lt_of_ge b (v.trans c)
  · have g := slide w hm (i := 0) (j := i)
      le_rfl (by omega) (by omega) (by omega)
      (by simpa only [mul_zero,add_zero,Nat.cast_add,Nat.cast_mul,mul_comm (i:ℤ)] using e)
    simp only [mul_zero,add_zero] at g
    have v : p (↑(x+i*h+m*h)) < p x := by
      rw [show (x:ℤ)+h*(i+m : ℤ) = ↑(x+i*h+m*h) by push_cast; ring] at g
      exact g
    exact not_lt_of_ge d (v.trans a)

end Erdos195.Billow

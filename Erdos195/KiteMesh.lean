import Erdos195.KiteGauge

/-! # Opposite subrays, arbitrarily large integral gaps -/

namespace Erdos195.Kite

open Erdos195.RayMerge Erdos195.Helm

def ray (A : Ray) (d z : ℕ) : Ray := fun i => A (z+d*i)

variable {A B : Ray} {z w d x y L : ℕ} {σ : ℤ} {g : ℕ → ℕ}

theorem ray_inj (a : Function.Injective A) (p : 0 < d) (z : ℕ) :
    Function.Injective (ray A d z) :=
  fun _ _ c => Nat.eq_of_mul_eq_mul_left p (Nat.add_left_cancel (a c))

theorem ray_clean (a : OneWay A) (p : 0 < d) (z : ℕ) : OneWay (ray A d z) := by
  intro i j k l u v w r
  have e := Nat.mul_pos p u
  have i := Nat.mul_lt_mul_of_pos_left v p
  apply a (by omega) (by omega)
  · nlinarith only [congrArg (d*·) w]
  nlinarith only [congrArg (d*·) r]

theorem ray_arrow (u : z+w+1=d) (h : Ahead (ray A d z) (ray B d w) x y) :
    Ahead A B (z+d*x) (w+d*y) := by
  unfold Ahead ray at *
  dsimp only at *
  rw [show z+d*x+(w+d*y)+1=d*(x+y+1) by rw [mul_add,mul_add,mul_one];omega]
  simpa only [mul_add,mul_left_comm d 2,add_assoc] using h

theorem ray_link (h : NoCross A B) (u : z+w+1=d) :
    NoCross (ray A d z) (ray B d w) :=
  fun _ _ _ _ a b r s => h _ _ _ _ a b (ray_arrow u r) (ray_arrow (by omega) s)

/-- Both the smaller abscissa and the absolute deviation are large. -/
def FarDrop (σ : ℤ) (g : ℕ → ℕ) (L : ℕ) (A : Ray) :=
  ∃ x y : ℕ, L ≤ x ∧ (L:ℤ) < σ*((y:ℤ)-3*x) ∧ σ*((y:ℤ)-3*x) ≤ g x ∧ A y < A x

theorem expand (p : Gauge g) (s : Side σ) (v : L+2*z < 2*d) (j : z < d)
    (q : Drop σ (fun i => g i/(2*d)) L (ray A d z)) : FarDrop σ g L A := by
  obtain ⟨x,y,h,r,a,b⟩ := q
  have m : x ≤ z+d*x := by have := Nat.le_mul_of_pos_left x (show 0 < d by omega);omega
  have t := p.mono m
  have e : (d:ℤ)*σ*((y:ℤ)-3*x) ≥ 2*d := by
    nlinarith only [mul_le_mul_of_nonneg_left r (Int.natCast_nonneg d)]
  have u : 2*((d:ℤ)*σ*((y:ℤ)-3*x)) ≤ g x := by
    have q : (↑(g x/(2*d)):ℤ)*(2*d) ≤ g x := by exact_mod_cast Nat.div_mul_le_self (g x) (2*d)
    nlinarith only [q,mul_le_mul_of_nonneg_left a (Int.natCast_nonneg d)]
  refine ⟨z+d*x,z+d*y,by omega,?_,?_,b⟩ <;> push_cast <;>
    rcases s with rfl|rfl <;> nlinarith

end Erdos195.Kite

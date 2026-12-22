import Erdos195.YardCone

/-! # Uniform three-plus comparisons force a radial bound on the same ray -/

namespace Erdos195.Yard
open Erdos195.Helm Erdos195.Spar Erdos195.RayMerge

variable {A : Ray} {K T x y e w h : ℕ}

theorem rung_at (b : 1 < h) (p : 0 < x) (q : h^K*x ≤ y) :
    ∃ n : ℕ, K ≤ n ∧ h^n*x ≤ y ∧ y < h^(n+1)*x := by
  have large : ∃ i : ℕ, y < h^(K+i+1)*x := by
    refine ⟨y,lt_of_lt_of_le (Nat.lt_pow_self b) ?_⟩
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.le_mul_of_pos_right _ p)
  refine ⟨K+Nat.find large,by omega,?_,Nat.find_spec large⟩
  by_cases z : Nat.find large = 0
  · simpa [z] using q
  have v := Nat.find_min large (show Nat.find large-1 < Nat.find large by omega)
  rw [show K+(Nat.find large-1)+1 = K+Nat.find large by omega] at v
  exact le_of_not_gt v

theorem pitch (p : 0 < K) (l : 16*K ≤ x) :
    ∃ h : ℕ, K*(3+3*h) < x ∧ 2*x ≤ 32*K*h := by
  let h := x/(8*K)
  have a : 8*K*h ≤ x := Nat.mul_div_le ..
  have b : x < 8*K*h+8*K := by
    have := Nat.mod_lt x (show 0<8*K by positivity)
    have := Nat.div_add_mod x (8*K)
    unfold h;omega
  rw [mul_assoc] at a b
  refine ⟨h,?_,?_⟩
  · rw [mul_add,mul_left_comm K 3,mul_comm K 3]
    omega
  rw [mul_assoc];omega

theorem Open.radius (g : Open K T A) (p : 0 < K) :
    Far (3^(32*K)) (16*K+T+1) (clock A) := by
  intro t u start weight
  obtain ⟨n,b,q,r⟩ := rung_at (by decide : 1 < 3) (by omega) weight
  obtain ⟨v,c,d⟩ := pitch p (show 16*K ≤ t by omega)
  have bound : u-3^n*t ≤ n*(3^n*v) := by
    rw [pow_succ',mul_assoc] at r
    have k : 2*t ≤ n*v := d.trans (Nat.mul_le_mul_right v b)
    have z := Nat.mul_le_mul_left (3^n) k
    rw [mul_left_comm n]
    rw [mul_left_comm (3^n) 2] at z
    omega
  have y := (g.spread p (show T < t by omega) c n _ bound).2 (by omega)
  rwa [target,Nat.add_sub_of_le q] at y

theorem Open.far (g : Open K T A) (p : 0 < K) :
    Far (2*3^(32*K)) (16*K+T+1) A := by
  intro t u s k
  have y : 3^(32*K)*(t+1) ≤ u+1 := by
    rw [show 2*3^(32*K)*t=3^(32*K)*(2*t) by ring] at k
    exact (Nat.mul_le_mul_left _ (show t+1≤2*t by omega)).trans (by omega)
  simpa only [clock,Nat.add_sub_cancel] using g.radius p (by omega) y

end Erdos195.Yard

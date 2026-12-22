import Erdos195.KiteSigned

/-! # A concrete aperture of order x/log x -/

namespace Erdos195.Kite

open Erdos195.RayMerge Erdos195.Helm

def step (i : ℕ) := 3^i/(i+1)

def logWidth (x : ℕ) := if x = 0 then 0 else step (Nat.log 3 x)

theorem step_mono : Monotone step := by
  apply monotone_nat_of_le_succ
  intro i
  have t : step i*(i+1) ≤ 3^i := Nat.div_mul_le_self ..
  apply (Nat.le_div_iff_mul_le (by omega : 0 < i+1+1)).mpr
  rw [pow_succ]
  nlinarith

theorem log_cost (x : ℕ) : logWidth x*(Nat.log 3 x+1) ≤ x := by
  unfold logWidth
  split
  · simp
  exact le_trans (Nat.div_mul_le_self ..) (Nat.pow_log_le_self _ (by assumption))

theorem step_heavy : ¬ Light step := by
  intro h
  have k := summable_geometric_of_lt_one (show 0 ≤ (1:ℝ)/3 by norm_num) (by norm_num)
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (h.add k)
  intro n
  have d : 3^n < (step n+1)*(n+1) := by
    have := Nat.mod_add_div (3^n) (n+1)
    have := Nat.mod_lt (3^n) (by omega : 0<n+1)
    unfold step
    rw [add_mul,one_mul,mul_comm (3^n/(n+1))]
    omega
  have v : (3:ℝ)^n < ((step n:ℝ)+1)*(n+1) := by exact_mod_cast d
  rw [div_pow,one_pow,← add_div]
  push_cast
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)

theorem log_gauge : Gauge logWidth := by
  constructor
  · intro x y e
    unfold logWidth
    by_cases h : x=0
    · simp [h]
    have w : y ≠ 0 := by omega
    simpa [h,w] using step_mono (Nat.log_mono_right (b:=3) e)
  · intro x
    exact le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (log_cost x)
  have f : (fun i => logWidth (3^i)) = step := by
    funext i
    simp [logWidth,Nat.log_pow (by decide : 1 < 3)]
  rw [f]
  exact step_heavy

/-- A nonzero unbounded offset below three and a drop in time, under
only one-way four-exclusion on the positive part of the ray. -/
theorem logarithm {A : Ray} (a : Function.Injective A) (h : OneWay A) (K L : ℕ) :
    ∃ x y : ℕ, L ≤ x ∧ y+L < 3*x ∧ K*(Nat.log 3 x+1)*(3*x-y) ≤ x ∧ A y < A x := by
  obtain ⟨x,y,u,v,r,c⟩ := lower a h (log_gauge.shrink (show 1 ≤ K+1 by omega)) L
  dsimp only at r
  have q : K*(3*x-y) ≤ logWidth x := by
    have i : 3*x-y ≤ logWidth x/(K+1) := by omega
    exact le_trans (Nat.mul_le_mul_right _ (show K ≤ K+1 by omega))
      (by rw [mul_comm];exact (Nat.le_div_iff_mul_le (by omega)).mp i)
  refine ⟨x,y,u,by omega,?_,c⟩
  rw [mul_right_comm]
  exact le_trans (Nat.mul_le_mul_right _ q) (log_cost x)

end Erdos195.Kite

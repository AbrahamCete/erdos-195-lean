import Erdos195.SpiralScale

/-!
# Remove only the new prime powers at one horizon

The smooth part is defined by a bounded maximum. This lets the proof
partition complete prime powers without any explicit factorization.
-/

namespace Erdos195.Spiral
open Ripple
noncomputable section

def stock (N Q : ℕ) :=
  by classical exact Nat.findGreatest (fun x => x ∣ N ∧ ∃ k : ℕ, x ∣ Q^k) N

variable {N Q S : ℕ}

theorem stock_spec (hn : 0 < N) (Q : ℕ) :
    stock N Q ∣ N ∧ ∃ k : ℕ, stock N Q ∣ Q^k := by
  classical
  exact Nat.findGreatest_spec (P := fun y => y ∣ N ∧ ∃ k : ℕ, y ∣ Q^k) hn ⟨one_dvd N,0,one_dvd _⟩

theorem stock_pos (hn : 0 < N) (Q : ℕ) : 0 < stock N Q :=
  Nat.pos_of_dvd_of_pos (stock_spec hn Q).1 hn

private theorem biggest (hn : 0 < N) {x : ℕ} (a : x ∣ N)
    {k : ℕ} (b : x ∣ Q^k) : x ≤ stock N Q := by
  classical
  by_contra! h
  exact Nat.findGreatest_is_greatest (P := fun y => y ∣ N ∧ ∃ k : ℕ, y ∣ Q^k)
    h (Nat.le_of_dvd hn a) ⟨a,k,b⟩

theorem stock_increases (hn : 0 < N) (h : Q ∣ S) : stock N Q ∣ stock N S := by
  obtain ⟨a,i,b⟩ := stock_spec hn Q
  obtain ⟨c,j,d⟩ := stock_spec hn S
  let v := Nat.lcm (stock N Q) (stock N S)
  have f : v ∣ S^(i+j) := Nat.lcm_dvd
    (dvd_trans b (dvd_trans (pow_dvd_pow_of_dvd h _) (pow_dvd_pow _ (Nat.le_add_right _ _))))
    (dvd_trans d (pow_dvd_pow _ (Nat.le_add_left _ _)))
  have ub := biggest hn (Nat.lcm_dvd a c) f
  have p := Nat.pos_of_dvd_of_pos (Nat.lcm_dvd a c) hn
  have e := le_antisymm ub (Nat.le_of_dvd p (Nat.dvd_lcm_right _ _))
  exact dvd_trans (Nat.dvd_lcm_left _ _) (dvd_of_eq e)

theorem spent (hn : 0 < N) {q : ℕ} (pr : q.Prime) (h : q ∣ Q) :
    ¬q ∣ N / stock N Q := by
  intro u
  obtain ⟨a,i,b⟩ := stock_spec hn Q
  have d : stock N Q*q ∣ N := by
    simpa only [Nat.mul_div_cancel' a] using Nat.mul_dvd_mul_left (stock N Q) u
  have f : stock N Q*q ∣ Q^(i+1) := by
    rw [pow_succ]
    exact Nat.mul_dvd_mul b h
  have e := biggest hn d f
  exact (lt_mul_of_one_lt_right (stock_pos hn _) pr.one_lt).not_ge e

def step (j : ℕ) : ℕ := horizon.factorial^j

theorem step_pos (j : ℕ) : 0 < step j := pow_pos (Nat.factorial_pos _) _

def wall (j : ℕ) := 2^step j - 1

theorem next_wall {i : ℕ} (j : ℕ) (hi : 0 < i) (hu : i ≤ horizon) :
    (2^step j)^i - 1 ∣ wall (j+1) := by
  rw [← pow_mul]
  apply Nat.pow_sub_one_dvd_pow_sub_one
  unfold step
  rw [pow_succ]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_factorial hi hu)

theorem wall_step (j : ℕ) : wall j ∣ wall (j+1) := by
  simpa only [wall,pow_one] using next_wall j (i := 1) (by decide)
    (by norm_num [horizon])

def layer (N j : ℕ) := stock N (wall (j+1)) / stock N (wall j)

theorem advance (hn : 0 < N) (j : ℕ) :
    stock N (wall j) * layer N j = stock N (wall (j+1)) :=
  Nat.mul_div_cancel' (stock_increases hn (wall_step j))

theorem quiet_factor (hn : 0 < N) (j : ℕ) :
    ∃ M, N = layer N j * M ∧ Quiet M (2^step j) := by
  let Q := wall j
  let S := wall (j+1)
  let r := N / stock N S
  refine ⟨stock N Q * r,?_,?_⟩
  · rw [mul_left_comm,← mul_assoc,advance hn]
    exact (Nat.mul_div_cancel' (stock_spec hn S).1).symm
  intro q pr qm i hi lu qi
  have a : q ∣ S := dvd_trans qi (next_wall j hi lu.le)
  have b := (pr.dvd_mul.mp qm).resolve_right (spent hn pr a)
  obtain ⟨k,d⟩ := (stock_spec hn Q).2
  exact pr.dvd_of_dvd_pow (dvd_trans b d)

end
end Erdos195.Spiral

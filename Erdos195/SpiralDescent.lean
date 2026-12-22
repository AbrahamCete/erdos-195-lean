import Erdos195.SpiralStrip
import Erdos195.SpiralShell

/-!
# Almost linear loss, uniformly over odd diameters

Charge the full prime powers appearing for the first time at each
stage.  One stage costs at most the appropriate root of the diameter.
-/

namespace Erdos195.Spiral
open Finset Ripple
noncomputable section

variable {N J : ℕ}

theorem cheap (hn : 0 < N) (J : ℕ) :
    ∃ j ≤ J, (layer N j)^(J+1) ≤ N := by
  by_contra! h
  have g : ∀ i ≤ J+1, N^i ≤ (stock N (wall i))^(J+1) := by
    intro i hi
    induction i with
    | zero =>
      rw [pow_zero]
      exact Nat.one_le_pow _ _ (stock_pos hn _)
    | succ i ih =>
      rw [pow_succ N,← advance hn,mul_pow]
      exact Nat.mul_le_mul (ih (by omega)) (h i (by omega)).le
  have a : N^(J+1) < (stock N (wall (J+1)))^(J+1) := by
    rw [pow_succ N,← advance hn,mul_pow]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (g J (by omega)))
      (Nat.mul_lt_mul_of_pos_left (h J le_rfl) (pow_pos (stock_pos hn _) _))
  exact a.not_ge (Nat.pow_le_pow_left (Nat.le_of_dvd hn (stock_spec hn _).1) _)

/-- Constants depend on the requested loss only, never on a factorization. -/
def cost (J : ℕ) := 1 + ∑ j ∈ range (J+1), tariff (step j)

theorem cost_pos (J : ℕ) : 0 < cost J := Nat.add_pos_left Nat.one_pos _

theorem cost_le {j : ℕ} (hj : j ≤ J) : tariff (step j) ≤ cost J := by
  unfold cost
  apply le_add_left
  exact single_le_sum (f := fun i => tariff (step i)) (s := range (J+1))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hj))

theorem cancel_price {P V : ℕ} (hn : 0 < N)
    (small : P^(J+1) ≤ N) (e : N ≤ P*V) : N^J ≤ V^(J+1) := by
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [← pow_succ']
  apply (Nat.pow_le_pow_left e (J+1)).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ small

/-- No exclusion of small primes, repeated prime powers, or short
doubling orbits; the only tests are on non-wrapping progressions. -/
theorem turns [NeZero N] {p : ZMod N → ℕ} (hp : Function.Injective p)
    (safe : Safe p) (odd : Odd N) (nn : 1 < N) (J : ℕ) :
    N^J ≤ (cost J * (debt p (2 * ·)).card)^(J+1) := by
  have hn : 0 < N := by omega
  obtain ⟨j,hj,b⟩ := cheap hn J
  obtain ⟨M,e,h⟩ := quiet_factor hn j
  apply cancel_price hn b
  exact (strip hp safe odd nn (step_pos j) e h).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (cost_le hj)))

end
end Erdos195.Spiral

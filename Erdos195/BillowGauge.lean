import Erdos195.BillowFlux

/-!
# Cofinal simultaneous centers against every summable reciprocal tariff

The index can also be required to beat the square of the octave
number. The polynomial margin makes the assertion nonvacuous for
arbitrarily many resolutions, steps, and allowed erasures.
-/

namespace Erdos195.Billow

open Filter

variable {w : ℕ → ℕ} {F : ℕ → ℝ}

theorem beats (d : ¬ Summable (flux w)) (hs : Summable F) (J : ℕ) :
    ∃ k ≥ J, F k < flux w k := by
  by_contra! h
  apply d
  rw [← summable_nat_add_iff J]
  apply Summable.of_nonneg_of_le (fun i => (flux_pos w (i+J)).le)
    (fun i => h (i+J) (by omega))
  exact (summable_nat_add_iff J).mpr hs

theorem margin (C r : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, C * (k^2)^r < 2^k := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt (2*r) (by norm_num : (1:ℝ) < 2)
  obtain ⟨K,h⟩ := eventually_atTop.mp (t.eventually_lt_const
    (show (0:ℝ) < 1 / (C+1:ℝ) by positivity))
  refine ⟨K,fun k hk => ?_⟩
  have v := h k hk
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,pow_mul] at v
  have e : (C:ℝ)*((k:ℝ)^2)^r < 2^k := by
    linarith only [v,show (0:ℝ) ≤ ((k:ℝ)^2)^r by positivity]
  exact_mod_cast e

theorem cheap (d : ¬ Summable (flux w)) (hf : ∀ i, 0 < F i)
    (hs : Summable (fun i => 1/F i)) (J C r : ℕ) :
    ∃ k ≥ J, ∃ b z : ℕ, (2:ℝ)^b < F k ∧ C * (2^b)^r < 2^k ∧
      Center w (2^k) z (2^b) := by
  obtain ⟨K,room⟩ := margin C r
  have s := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  obtain ⟨k,hk,h⟩ := beats d (hs.add s) (J+K+1)
  have kp : 0 < k := by omega
  change 1/F k + 1/(k:ℝ)^2 < 1/(2:ℝ)^(index w k) at h
  have g : (2:ℝ)^(index w k) < F k := lt_of_one_div_lt_one_div (hf k)
    (lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) h)
  have small : (2:ℕ)^(index w k) < k^2 := by
    have u : (2:ℝ)^(index w k) < (k:ℝ)^2 :=
      lt_of_one_div_lt_one_div (by positivity)
        (lt_of_le_of_lt (le_add_of_nonneg_left (one_div_pos.mpr (hf k)).le) h)
    exact_mod_cast u
  obtain ⟨z,c⟩ := center w k
  exact ⟨k,by omega,index w k,z,g,lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small.le r)) (room k (by omega)),c⟩

/-- A single test includes all zooms and erasures of one octave. -/
def Billows (w : ℕ → ℕ) :=
  ∀ F : ℕ → ℝ, (∀ i, 0 < F i) → Summable (fun i => 1/F i) →
    ∀ J N C r : ℕ, ∃ k ≥ J, ∃ b z : ℕ,
      (2:ℝ)^b < F k ∧ C * (2^b)^r < 2^k ∧
      (∀ i ≥ 2^k, N ≤ w i) ∧ Center w (2^k) z (2^b)

/-- This uses only the single-ray exclusion of inward fours. -/
theorem billow (hw : Function.Injective w) (h : AgainstRay w) : Billows w := by
  intro F hf hs J N C r
  obtain ⟨p,hp,_,e⟩ := Outward.extend hw h
  obtain ⟨A,late⟩ := radius hp (2*N)
  obtain ⟨k,large,b,z,g,m,c⟩ := cheap (divergent hw h) hf hs (J+A) C r
  refine ⟨k,by omega,b,z,g,m,?_,c⟩
  intro i hi
  have := Nat.lt_two_pow_self (n := k)
  have v := late i (by omega)
  rw [e] at v
  omega

end Erdos195.Billow

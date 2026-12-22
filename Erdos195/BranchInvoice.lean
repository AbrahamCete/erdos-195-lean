import Erdos195.BranchRate

/-! # A general account for buying a power-law comparison test -/

namespace Erdos195.Branch
open Surge

theorem cheap_linear (b : ℕ) : Cheap (fun i => i+b) := by
  have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1
    (by norm_num : ‖(1/2:ℝ)‖ < 1)
  have h₂ := summable_geometric_two.mul_left (b : ℝ)
  apply (h₁.add h₂).congr
  intro i
  simp only [pow_one,Nat.cast_add,div_pow,one_pow]
  ring

theorem cheap_mul {a : ℕ → ℕ} (h : Cheap a) (m : ℕ) :
    Cheap (fun i => m*a i) := by
  apply (Summable.mul_left (m:ℝ) h).congr
  intro i
  rw [Nat.cast_mul,mul_div_assoc]

def account (K : ℕ) (L : ℤ) {a : ℕ → ℕ} (ha : Cheap a) : Budget where
  scale := 10^26+L^(4*K)
  rate := fun j => (j+cumulative a j)*(4*K)
  mono := fun _ _ h => Nat.mul_le_mul_right _ (Nat.add_le_add h (cumulative_mono a h))
  cheap := by
    have hc : Cheap (fun i => i) := by simpa using cheap_linear 0
    simpa only [mul_comm (4*K)] using cheap_mul (cheap_add hc (cheap_cumulative ha)) (4*K)

variable {K : ℕ} {a : ℕ → ℕ} {L : ℤ}

theorem charge (ha : Cheap a) (hL : 1 ≤ L) (j : ℕ) :
    (L*2^(a j)*2^j)^(4*K) ≤ Branch.fee (account K L ha) j := by
  have hh : a j ≤ cumulative a j := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
    (show j ∈ Finset.range (j+1) from Finset.mem_range.mpr (by omega))
  rw [show L*2^(a j)*2^j=L*2^(j+a j) by rw [pow_add];ring,
    mul_pow,←pow_mul]
  have hs : L^(4*K) ≤ (account K L ha).scale :=
    le_add_of_nonneg_left (by positivity)
  have he : (j+a j)*(4*K) ≤ (account K L ha).rate j :=
    Nat.mul_le_mul_right _ (by omega)
  exact mul_le_mul hs
    ((pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) he).trans (le_add_of_nonneg_left (by positivity)))
    (by positivity) ((by positivity : 0 ≤ L^(4*K)).trans hs)

end Erdos195.Branch

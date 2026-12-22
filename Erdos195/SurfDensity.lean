import Erdos195.SurfLimit

/-! # A positive lower bound in every small cylinder gives total coverage -/

namespace Erdos195.Surf
open Erdos195.Span Filter

namespace Stop

variable {Z : Stop} {k i j : ℕ} {a b d m r s x : ℤ}

theorem split_pair (Z : Stop) (k : ℕ) (r u : ℤ) :
    (Z.part (k+1) (2^k*u+r)).size + (Z.part (k+1) (2^k*(1-u)+r)).size =
      2*(Z.part k r).size := by
  have eq (s t : ℤ) (h : 2 ∣ s-t) :
      (Z.part (k+1) (2^k*s+r)).size = (Z.part (k+1) (2^k*t+r)).size := by
    apply part_move
    rw [add_sub_add_right_eq_sub,←mul_sub,pow_succ]
    exact mul_dvd_mul_left _ h
  have hh := Z.split_two k r
  by_cases h : 2 ∣ u
  · rw [eq u 0 (by omega),eq (1-u) 1 (by omega),mul_zero,zero_add,mul_one];exact hh
  rw [eq u 1 (by omega),eq (1-u) 0 (by omega),mul_zero,zero_add,mul_one,add_comm]
  exact hh

theorem packed (h : Z.mark k r) : (Z.part k r).size = 1 := by
  apply le_antisymm (size_le _)
  have he : (Z.part k r).mark 0 0 := by simpa
  exact ((Z.part k r).origin he).ge.trans ((Z.part k r).share_size _)

/-- Finite-cylinder density theorem. A stopped set cannot leave a
positive limiting complement while meeting each cell in proportion
at least `1/C`. Only sufficiently fine resolutions are needed. -/
theorem full {C : ℝ} (h : ∀ k ≥ j, ∀ r ∈ row (2^k), 1 ≤ C*(Z.part k r).size) :
    Z.size = 1 := by
  have hh (k : ℕ) (hk : j ≤ k) : (C-1)*Z.share k + 1 ≤ C*Z.size := by
    rw [share,frac,←avg_mul,←Z.split_size k,←avg_mul,←avg_const k 1,←avg_add]
    apply avg_mono
    intro x hx
    unfold flag
    split
    · rename_i h₀
      rw [packed h₀,avg_const];linarith
    simpa using h k hk x hx
  have hi : (C-1)*Z.size + 1 ≤ C*Z.size :=
    le_of_tendsto ((Z.tend.const_mul (C-1)).add_const 1)
      (eventually_atTop.2 ⟨j,hh⟩)
  exact le_antisymm Z.size_le (by linarith)

end Stop

end Erdos195.Surf

import Erdos195.Outward

/-! # Summable budgets for dyadic-step progressions -/

namespace Erdos195.Short

variable {B : ℕ → ℝ}

private theorem cap_cost : Summable (fun i : ℕ => ((i:ℝ)+1) / 2^i) := by
  have hh := summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1/2:ℝ)‖ < 1)
  simpa only [one_div, inv_pow, pow_one, add_mul, one_mul, div_eq_mul_inv] using
    hh.add summable_geometric_two

theorem discretize (hB : ∀ i, 0 < B i) (hs : Summable (fun i => 1/B i)) :
    ∃ W : ℕ → ℕ, (∀ i, 0 < W i ∧ W i ≤ 2^i) ∧
      Summable (fun i : ℕ => ((i:ℝ)+1) / W i) ∧
      ∀ i t : ℕ, t < W i → (t : ℝ) ≤ ((i:ℝ)+1) * B i := by
  classical
  have big (i : ℕ) : ∃ n : ℕ, ((i:ℝ)+1)*B i < n := exists_nat_gt _
  let w (i : ℕ) := Nat.find (big i)
  have he (i : ℕ) : ((i:ℝ)+1) * B i < w i := Nat.find_spec (big i)
  have hw (i : ℕ) : 0 < (w i : ℝ) := by
    have := hB i
    exact (by positivity : 0 < ((i:ℝ)+1)*B i).trans (he i)
  refine ⟨fun i => min (2^i) (w i),
    fun i => ⟨lt_min (by positivity) (by exact_mod_cast hw i),min_le_left _ _⟩,?_,?_⟩
  · apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (cap_cost.add hs)
    intro i
    have hb := hB i
    dsimp only
    rcases le_total (2^i) (w i) with h | h
    · rw [min_eq_left h,Nat.cast_pow,Nat.cast_ofNat]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right h]
      apply le_trans _ (le_add_of_nonneg_left (by positivity))
      rw [div_le_div_iff₀ (hw i) hb,one_mul]
      exact (he i).le
  · intro i t ht
    exact not_lt.mp (Nat.find_min (big i) ((lt_min_iff.mp ht).2))

/-- The extra logarithmic factor in the comparison budget can
be chosen as a square of an iterated logarithm of the location. -/
theorem log_cost :
    Summable (fun i : ℕ => 1 / (((i:ℝ)+1) * (↑(Nat.log 2 (i+1))+1)^2)) := by
  let f (i : ℕ) := 1 / ((i:ℝ) * (↑(Nat.log 2 i)+1:ℝ)^2)
  have hh : Summable f := by
    apply (summable_condensed_iff_of_nonneg _ _).mp
    · convert Outward.log_cost using 1
      funext i
      unfold f
      rw [Nat.log_pow (by decide : 1 < 2),Nat.cast_pow,Nat.cast_ofNat]
      field_simp
    · intro i; unfold f; positivity
    · intro m n hm hmn
      unfold f
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
  simpa only [f,Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr hh

end Erdos195.Short

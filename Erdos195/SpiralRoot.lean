import Erdos195.SpiralTurn

/-!
# A quantitative test for invariance under a root of unity
-/

namespace Erdos195.Spiral
open Finset AddChar ZMod
noncomputable section

private theorem telescoping {u : ℂ} (h : ‖u‖ = 1) (z : ℂ) (i : ℕ) :
    ‖z-u^i*z‖ ≤ i*‖z-u*z‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',mul_assoc,show z-u*(u^i*z) = z-u*z+u*(z-u^i*z) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,h,one_mul,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add_left ih _

theorem root_gap {R : ℕ} (hr : 0 < R) {u : ℂ}
    (nu : ‖u‖ = 1) (eu : u^R = 1) (ne : u ≠ 1) (z : ℂ) :
    ‖z‖ ≤ R*‖z-u*z‖ := by
  have vanish : ∑ i ∈ range R, u^i = 0 := by
    have e := geom_sum_mul u R
    rw [eu,sub_self] at e
    exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr ne)
  have e : ∑ i ∈ range R, (z-u^i*z) = (R:ℂ)*z := by
    rw [sum_sub_distrib,← sum_mul,vanish,zero_mul,sub_zero,sum_const,card_range,nsmul_eq_mul]
  have b : ‖(R:ℂ)*z‖ ≤ (R:ℝ)*(R*‖z-u*z‖) := by
    rw [← e]
    apply (norm_sum_le _ _).trans
    have h : ∑ i ∈ range R, ‖z-u^i*z‖ ≤ ∑ _i ∈ range R, (R:ℝ)*‖z-u*z‖ := by
      exact sum_le_sum (fun i hi => (telescoping nu z i).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hi).le) (norm_nonneg _)))
    simpa only [sum_const,card_range,nsmul_eq_mul] using h
  rw [norm_mul,Complex.norm_natCast] at b
  exact (mul_le_mul_iff_right₀ (show (0:ℝ) < R by exact_mod_cast hr)).mp b

variable {m : ℕ} {r : ZMod m}

theorem order_divides : addOrderOf r ∣ m := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_eq_mul,natCast_self,zero_mul]

theorem returns {D t : ℕ} (hd : 1 < D) :
    addOrderOf r ∣ D^t-1 ↔ (D:ZMod m)^t*r = r := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_eq_mul,
    Nat.cast_sub (Nat.one_le_pow _ _ (by omega : 0 < D)),
    Nat.cast_pow,Nat.cast_one,sub_mul,one_mul,sub_eq_zero]

theorem phase [NeZero m] {R D c : ℕ} (hd : 1 < D) (hr : 1 < R) (he : R = addOrderOf r)
    (h : ∀ q : ℕ, q.Prime → q ∣ R → Odd q ∧ q ∣ D-1 ∧ ¬ q ∣ c) (z : ℂ) :
    ‖z‖ ≤ R*‖z-stdAddChar ((↑(c * wind D R.totient : ℕ) : ZMod m)*r)*z‖ := by
  apply root_gap (by omega)
  · rw [stdAddChar_apply,Circle.norm_coe]
  · rw [← map_nsmul_eq_pow,nsmul_eq_mul,mul_left_comm,he,
      ← nsmul_eq_mul (addOrderOf r) r,addOrderOf_nsmul_eq_zero,mul_zero,map_zero_eq_one]
  · rw [← (stdAddChar (N := m)).map_zero_eq_one,ne_eq,injective_stdAddChar.eq_iff,
      ← nsmul_eq_mul,← addOrderOf_dvd_iff_nsmul_eq_zero,← he]
    exact wind_moves hd hr c h

end
end Erdos195.Spiral

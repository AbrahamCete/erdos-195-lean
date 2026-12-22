import Erdos195.RippleRank

/-!
# An almost increasing permutation transports a rank signal

Each backwards edge pays for at most two changes at any cut. In
particular, under a multiplier with few backwards edges a large
coefficient persists along its frequency orbit.
-/

namespace Erdos195.Ripple
open Finset AddChar ZMod
open scoped BigOperators
noncomputable section

variable {N : ℕ} [NeZero N] (p : ZMod N → ℕ)

def debt (p : ZMod N → ℕ) (D : ZMod N → ZMod N) : Finset (ZMod N) :=
  {x | p (D x) < p x}

theorem cut_change (t : ℕ) (x y : ZMod N) :
    |cut p t x - cut p t y| ≤ (if p y < p x then 2 else 0) + cut p t x - cut p t y := by
  by_cases h : p y < p x
  · simp only [h,ite_true,cut]
    split_ifs <;> norm_num
  have a := rank_mono (Nat.le_of_not_gt h)
  simp only [h,ite_false,zero_add,cut]
  split_ifs <;> first | omega | norm_num

theorem total_change {D : ZMod N → ZMod N} (h : Function.Bijective D) (t : ℕ) :
    ∑ x, |cut p t x - cut p t (D x)| ≤ 2*((debt p D).card:ℝ) := by
  apply (sum_le_sum (s := univ) (fun x _ => cut_change p t x (D x))).trans
  rw [sum_sub_distrib,sum_add_distrib,Fintype.sum_bijective D h
    (fun x => cut p t (D x)) (cut p t) (fun _ => rfl),add_sub_cancel_right]
  simp only [debt,← sum_filter,sum_const,nsmul_eq_mul]
  exact le_of_eq (mul_comm _ _)

def loss (p : ZMod N → ℕ) (d : ZMod N) : ℝ :=
  2*((debt p (d * ·)).card:ℝ) / N

theorem drift {d : ZMod N} (h : Function.Bijective (d * ·)) (t : ℕ) (r : ZMod N) :
    ‖fourier (cut p t) r‖ - ‖fourier (cut p t) (d*r)‖ ≤ loss p d := by
  apply (norm_sub_norm_le _ _).trans
  have e : fourier (cut p t) r =
      𝔼 x, (cut p t (d*x) : ℂ)*stdAddChar (x*(d*r)) := by
    symm
    exact Fintype.expect_bijective _ h _ (fun x => (cut p t x : ℂ)*stdAddChar (x*r))
      (fun x => by rw [mul_left_comm,mul_assoc])
  rw [e]
  simp only [fourier,coeff,id,← expect_sub_distrib,← sub_mul,← Complex.ofReal_sub]
  simp only [Fintype.expect_eq_sum_div_card,ZMod.card,norm_div,Complex.norm_natCast]
  unfold loss
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,stdAddChar_apply,
    Circle.norm_coe,mul_one,abs_sub_comm (cut p t (d*_))]
  exact total_change p h t

theorem iterated {d : ZMod N} (h : Function.Bijective (d * ·))
    (t : ℕ) (r : ZMod N) (i : ℕ) :
    ‖fourier (cut p t) r‖ - i*loss p d ≤ ‖fourier (cut p t) (d^i*r)‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',mul_assoc,Nat.cast_succ]
    linarith only [ih,drift p h t (d^i*r)]

theorem budget (t : ℕ) : ∑ r, ‖fourier (cut p t) r‖^2 ≤ 1 := by
  rw [parseval_full]
  refine expect_le univ_nonempty fun x _ => ?_
  unfold cut
  split <;> norm_num

end
end Erdos195.Ripple

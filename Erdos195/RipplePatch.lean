import Erdos195.RippleSample
import Erdos195.RippleBox
import Erdos195.RippleTests

/-!
# A Fourier estimate on genuine five-term progressions

Re-sample just the two coordinates that the other two factors
respectively do not see. Only the distinguished factor needs to have
small Fourier coefficients.
-/

namespace Erdos195.Ripple
open Finset Function
open scoped BigOperators
noncomputable section

variable {N K : ℕ} [NeZero N] {i : ℕ} {j k : Fin 5}

omit [NeZero N] in
theorem shift_injective (room : 32*K ≤ N) (hi : i ≤ 4) (ne : i ≠ j.val) :
    Function.Injective (shift (K := K) N i j) := by
  intro v w h
  have B (v w : Fin K) : i*v.val+j.val*w.val < N := by
    have : 0 < K := v.pos
    have := Nat.mul_le_mul hi v.isLt.le
    have := Nat.mul_le_mul (show j.val ≤ 4 by omega) w.isLt.le
    omega
  have E : ((i*v.val + j.val*w.val : ℕ) : ZMod N) =
      ((i*w.val+j.val*v.val : ℕ) : ZMod N) := by
    unfold shift at h
    simp only [Nat.cast_add,Nat.cast_mul]
    rw [sub_mul,sub_mul, sub_eq_sub_iff_add_eq_add] at h
    exact h
  have H := congrArg ZMod.val E
  rw [ZMod.val_natCast_of_lt (B v w),ZMod.val_natCast_of_lt (B w v)] at H
  apply Fin.ext
  rcases Nat.lt_or_gt_of_ne ne with a | a
  · apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt a)
    rw [Nat.sub_mul,Nat.sub_mul]
    omega
  · apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt a)
    rw [Nat.sub_mul,Nat.sub_mul]
    omega

variable [NeZero K]

theorem patch (room : 32*K ≤ N) (wide : N ≤ 64*K)
    (hi : i ≤ 4) (ij : i ≠ j.val) (ik : i ≠ k.val) (jk : j ≠ k)
    (f g h : ZMod N → ℝ) {δ : ℝ} (pos : 0 ≤ δ) (hf : ∀ r, ‖fourier f r‖ ≤ δ)
    (hg : ∀ x, |g x| ≤ 20) (hh : ∀ y, |h y| ≤ 20) (q : Draw K) :
    |𝔼 v, 𝔼 w, let u := update (update q j v) k w
      f (z N i u)*g (z N j.val u)*h (z N k.val u)| ≤ δ * 25600 := by
  let p := fun v => z N i (update q j v) - shift N i k (q k)
  have a : Function.Injective p := by
    intro v w E
    unfold p at E
    rw [z_update,z_update] at E
    exact shift_injective room hi ij (add_left_cancel (sub_left_inj.mp E))
  let G := fun v => h (z N k.val (update q j v))
  let H := fun w => g (z N j.val (update q k w))
  have b := box_bound p (shift N i k) a (shift_injective room hi ik)
    (by simpa only [Fintype.card_fin] using wide) f pos hf G H
    (fun _ => hh _) (fun _ => hg _)
  apply le_trans _ b
  apply le_of_eq
  congr 1
  refine expect_congr rfl fun v _ => expect_congr rfl fun w _ => ?_
  have e : z N i (update (update q j v) k w) = p v + shift N i k w := by
    rw [z_update,update_of_ne jk.symm]
  dsimp only
  rw [e,diagonal,update_comm jk,diagonal,mul_right_comm]

theorem triangle (room : 32*K ≤ N) (wide : N ≤ 64*K)
    (i j k : ℕ) (t : Three i j k) (f g h : ZMod N → ℝ) {δ : ℝ}
    (pos : 0 ≤ δ) (hf : ∀ r, ‖fourier f r‖ ≤ δ)
    (hg : ∀ x, |g x| ≤ 20) (hh : ∀ y, |h y| ≤ 20) :
    |𝔼 q : Draw K, f (z N i q)*g (z N j q)*h (z N k q)| ≤ δ * 25600 := by
  obtain ⟨hi,hj,hk,ij,jk,ki⟩ := t
  let a : Fin 5 := ⟨j,by omega⟩
  let b : Fin 5 := ⟨k,by omega⟩
  rw [resample₂ a b]
  apply le_trans (abs_expect_le _ _)
  exact expect_le univ_nonempty fun q _ =>
    patch (j := a) (k := b) room wide hi ij ki.symm (fun e => jk (congrArg Fin.val e))
      f g h pos hf hg hh q

end
end Erdos195.Ripple

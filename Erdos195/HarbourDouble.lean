import Erdos195.HarbourPush

/-! # The whole cost of a doubling is at most (4m+1) fees -/

namespace Erdos195.Harbour

open Sieve Ray

variable {A : Angle} {V C h t : ℕ} {u : ℕ → ℕ} {D : Set ℕ} {e : Preference} {F : Set ℤ}
  {v : ℝ}

theorem double (s : Scale A V C u h t) (hm : Monotone u)
    (hn : ¬Burst A V C D u e F) (hv : v ≤ 1)
    (pool : Pool D e F (u t-h) (A.width*2^t) v) :
    Pool D e F (u (t+1)-h) (A.width*2^(t+1))
      (v-(A.width+1:ℝ)*fee D (u t-h)) := by
  have adv (j : ℕ) (hj : j ≤ A.width) :
      Pool D e F (u t-h) ((A.width+j:ℤ)*2^t) (v-j*fee D (u t-h)) := by
    induction j with
    | zero => simpa
    | succ j ih =>
      have h₀ : v-j*fee D (u t-h) ≤ 1 :=
        (sub_le_self _ (mul_nonneg (by positivity) (fee_pos _ _).le)).trans hv
      have hh := push s hm hn (p := A.width+j) (by omega) (by omega) h₀
      push_cast at hh ⊢
      specialize hh (ih (by omega))
      rwa [← add_assoc,add_mul (j:ℝ),one_mul,← sub_sub]
  have hr := (adv A.width le_rfl).refine
    (Nat.sub_le_sub_right (hm (Nat.le_succ t)) h)
  rw [show ((A.width:ℤ)+A.width)*2^t = (A.width:ℤ)*2^(t+1) by rw [pow_succ]; ring] at hr
  rwa [add_mul,one_mul,← sub_sub]

theorem outside (hl : u t-h ≤ t) (hv : fee D (u t-h) ≤ v)
    (pool : Pool D e F (u t-h) (A.width*2^t) v) :
    ∃ x ∈ F, (2:ℤ)^t ≤ x := by
  let l := u t-h
  obtain ⟨r,hr,hr',_,he⟩ := word D e l 0 (by positivity)
  have ht : (2:ℤ)^l ≤ 2^t := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hl
  have h₀ : ∀ i < l, key e (2^t+r) i = key e r i := by
    intro i hi
    simpa using key_below e (hi.trans_le hl) r 1
  have hu : upper D e (2^t+r) l = fee D l := by
    simp [upper,fee,label_eq (D := D) h₀,he]
  have hm : (2:ℤ) ≤ A.width := by
    have := A.pos
    unfold Angle.width
    omega
  have := mul_le_mul_of_nonneg_right hm (show (0:ℤ) ≤ 2^t by positivity)
  exact ⟨2^t+r,pool _ (by omega) (by omega) (hu.le.trans hv),by omega⟩

end Erdos195.Harbour

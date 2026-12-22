import Erdos195.SpanAccess
import Erdos195.TackSaving

/-! # Achieving the power saving on a physical corridor -/

namespace Erdos195.Span
open Erdos195.Tack

def threshold : ℕ := 2^16

theorem saving {K : ℕ} (hk : threshold ≤ K) : W^(32*K) ≤ (W*U)^(16*K-9) := by
  have hb : 809*4*324 ≤ 16*K-9 := by unfold threshold at hk;omega
  have he := overtake 809 (by rfl) _ hb
  rw [mul_pow,show 32*K=(16*K-9)+(18+(16*K-9)) by omega,pow_add,pow_add W 18]
  exact mul_le_mul_of_nonneg_left he (pow_nonneg (by decide) _)

theorem fast {k : ℕ} {m : ℤ} (h : 65*W^k < m) : Fare m (U^k) where
  nonneg := pow_nonneg (by decide) _
  short := fun w hn t => lt_of_le_of_lt (transport w k 0 _ t le_rfl w.len le_rfl
    (by rwa [sub_zero])) h

theorem pace {K : ℕ} {X : ℤ} (hk : threshold ≤ K) (hx : 1 ≤ X) :
    ∃ (L : ℤ) (n : ℕ) (v : ℤ), Fare (2^n) L ∧ 6*X ≤ 2^n*L ∧
      57000*(4096*2^n) ≤ 10^23*v ∧ 1 ≤ v ∧ v^(32*K) ≤ X^(16*K-9) := by
  have he : ∃ k : ℕ, X < (W*U)^k := pow_unbounded_of_one_lt X (by decide : 1 < W*U)
  have hn := Nat.find_spec he
  cases h : Nat.find he with
  | zero => rw [h,pow_zero] at hn; omega
  | succ k =>
    have hu := le_of_not_gt (Nat.find_min he (show k < Nat.find he by omega))
    rw [h,mul_pow] at hn
    have hr : 0 < W^(k+1) := pow_pos (by decide) _
    obtain ⟨n,h₁,h₂⟩ := dyadic (show 0 < 66*W^(k+1) by omega)
    refine ⟨U^(k+1),n,W^k,fast (by omega : 65*W^(k+1)<2^n),?_,?_,one_le_pow₀ (by decide),?_⟩
    · have h₃ := mul_le_mul_of_nonneg_right
        (show 6*W^(k+1) ≤ (2:ℤ)^n by omega) (pow_nonneg (by decide : 0 ≤ U) (k+1))
      rw [mul_assoc] at h₃
      omega
    · rw [pow_succ] at h₂
      have hh : 0 ≤ W^k := pow_nonneg (by decide) _
      unfold W at *;omega
    · rw [←pow_mul,mul_comm k,pow_mul]
      apply le_trans (pow_le_pow_left₀ (pow_nonneg (by decide) _) (saving hk) k)
      rw [←pow_mul,mul_comm _ k,pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (by decide) _) hu _

end Erdos195.Span

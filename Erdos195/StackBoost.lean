import Erdos195.StackMetal

/-! # Amplification with a fresh rule at each step -/

namespace Erdos195.Stack

theorem narrow {R T B : ℤ} (hr : 64 ≤ R) (ht : 1 ≤ T) (hb : R*T ≤ B) :
    Narrow R (2*B-T) (2*B) := by
  have := mul_le_mul_of_nonneg_right hr (by omega : 0 ≤ T)
  refine ⟨by omega,by omega,?_⟩
  rw [show 2*B-(2*B-T) = T by omega]
  omega

namespace Tower

variable {V R H U T : ℤ} {K s m L k n : ℕ} {v : Tower K V R}

theorem reset (c : Kit K s m L V R) (hk : k+1 ≤ L) (lo : v.Low n T (k+1) m)
    (hi : v.High n H U (k+1) m) (hf : v.Floor n T) (hl : R*T ≤ H)
    (hs : Narrow R H U) :
    ∃ j B : ℤ, (0 ≤ j ∧ j < 2) ∧ Thin K (Hit v.p v.u V R j (Shell H U)) ∧
      Shell H U B ∧ (v.down j).High n (2*B-T) (2*B) k m := by
  obtain ⟨j,hj,h⟩ := v.base hs
  obtain ⟨E,he,hg⟩ := lo.rich c hk h
  have := c.pos
  obtain ⟨b,⟨hb,hu,hz⟩,hn⟩ := (hi (1-j)).pick (by omega : m < 14*m) he
  have he' : b%2 ≠ j := by have := hz.even; omega
  exact ⟨j,v.u b,hj,h,hu,(hg b hn).images hj le_rfl le_rfl c.start
    (returns c hf hb hu he' (hl.trans hu.1))⟩

theorem multiply (c : Kit K s m L V R) (hk : k ≤ L) (lo : v.Low n T k m)
    (hi : v.High n H U k m) (hf : v.Floor n T) (hl : R*T ≤ H)
    (hs : Narrow R H U) :
    Supply (14*m) (fun x => v.p x < n ∧
      Shell (2^k*(H-T)+T) (2^k*U) (v.u x)) := by
  induction k generalizing v H U with
  | zero =>
    apply (hi 0).mono
    exact fun _ hx => ⟨hx.1,by simpa using hx.2.1⟩
  | succ k ih =>
    obtain ⟨j,B,_,_,⟨hb,hu⟩,high⟩ := reset c hk lo hi hf hl hs
    have ht := c.start.trans (Low.scale lo c.pos)
    have := mul_le_mul_of_nonneg_right c.big (show 0 ≤ T by omega)
    have hr := narrow c.big ht (hl.trans hb)
    have pass := ih (Nat.le_of_succ_le hk) (Net.down lo j) high (hf.down j) (by omega) hr
    apply pass.map (fun x => 2*x+j)
    · rintro x ⟨hx,⟨he,hg⟩⟩
      change _ ≤ v.u (2*x+j) at he
      change v.u (2*x+j) ≤ _ at hg
      have hh := mul_le_mul_of_nonneg_left hb (show (0:ℤ) ≤ 2^k by positivity)
      have hh' := mul_le_mul_of_nonneg_left hu (show (0:ℤ) ≤ 2^k by positivity)
      rw [pow_succ]
      exact ⟨hx,by unfold Shell; constructor <;> linarith⟩
    · intro a b _ _ he
      omega

end Tower
end Erdos195.Stack

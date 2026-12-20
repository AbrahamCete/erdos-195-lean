import Erdos195.FixedOutward
import Erdos195.OutwardNat

/-! # The finite menu already works on one ray -/

namespace Erdos195

theorem fixed_outward_nat {p : ℕ → ℕ} (hp : Function.Injective p)
    (h : ∀ a t : ℕ, 0 < t → p (a+3*t) < p (a+2*t) → p (a+2*t) < p (a+t) →
      p (a+t) < p a → False)
    (K : ℕ) :
    ∃ z : ℕ, 0 < z ∧ z ≤ 2^53*(K+1) ∧ z%2 = 1 ∧
    ∀ B n m : ℕ, ∃ x k : ℕ, B < x ∧ m ≤ k ∧ 2^m ∣ x ∧
      let t := 2^k*z
      2*K*t ≤ x ∧ n ≤ p x ∧ p x < p (x+t) ∧ p (x+t) < p (x+2*t) := by
  obtain ⟨q,hi,hh,eq⟩ := Outward.extend hp h
  obtain ⟨z,hz,hu,ho,hr⟩ := Outward.fixed hi hh K
  lift z to ℕ using hz.le
  refine ⟨z,by omega,by exact_mod_cast hu,by omega,?_⟩
  intro B n m
  obtain ⟨x,k,hx,hk,hd,hs,hn,h₁,h₂⟩ := hr B (2*n) m
  lift x to ℕ using (by omega)
  rw [← show (↑(x+2^k*z):ℤ) = x+2^k*(z:ℤ) by push_cast; rfl] at h₁ h₂
  rw [← show (↑(x+2*(2^k*z)):ℤ) = x+2*(2^k*(z:ℤ)) by push_cast; rfl] at h₂
  simp only [eq] at hn h₁ h₂
  exact ⟨x,k,by omega,hk,by exact_mod_cast hd,by exact_mod_cast hs,by omega,by omega,by omega⟩

end Erdos195

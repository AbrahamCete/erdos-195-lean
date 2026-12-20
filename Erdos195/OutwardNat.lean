import Erdos195.Outward

/-! # The single-ray variant needs no assumption on a second ray -/

namespace Erdos195

theorem Outward.extend {p : ℕ → ℕ} (hp : Function.Injective p)
    (h : ∀ a t : ℕ, 0 < t → p (a+3*t) < p (a+2*t) → p (a+2*t) < p (a+t) →
      p (a+t) < p a → False)
    : ∃ q : Ranking, Function.Injective q ∧ Outward.Against q ∧
      ∀ i : ℕ, q i = 2*p i := by
  let q : Ranking := fun i => if 0 ≤ i then 2*p i.toNat else 2*i.natAbs+1
  have hi : Function.Injective q := by
    intro i j he
    unfold q at he
    split_ifs at he
    · have := hp (show p i.toNat = p j.toNat by omega)
      omega
    all_goals omega
  have hh : Outward.Against q := by
    intro a t ha ht h₁ h₂ h₃
    have e (i : ℕ) : q (a+i*t) = 2*p (a.toNat+i*t.toNat) := by
      have := mul_nonneg (show (0:ℤ) ≤ i by omega) ht.le
      have he : a+(i:ℤ)*t = (↑(a.toNat+i*t.toNat):ℤ) := by
        push_cast
        rw [Int.toNat_of_nonneg ha,Int.toNat_of_nonneg ht.le]
      rw [he]
      simp only [q,Int.natCast_nonneg,↓reduceIte,Int.toNat_natCast]
    have e₀ := e 0
    have e₁ := e 1
    have e₂ := e 2
    have e₃ := e 3
    norm_num at e₀ e₁ e₂ e₃
    exact h a.toNat t.toNat (by omega) (by omega) (by omega) (by omega)
  exact ⟨q,hi,hh,fun i => by simp [q]⟩

/-- An arithmetic progression going back towards the origin is
the only kind of ordered four excluded in this one-sided result. -/
theorem outward_nat {p : ℕ → ℕ} (hp : Function.Injective p)
    (h : ∀ a t : ℕ, 0 < t → p (a+3*t) < p (a+2*t) → p (a+2*t) < p (a+t) →
      p (a+t) < p a → False)
    {B : ℕ → ℝ} (hB : ∀ i, 0 < B i) (hs : Summable (fun i => 1/B i)) (A n : ℕ) :
    ∃ k : ℕ, A ≤ k ∧ ∃ x t : ℕ, 2^k ≤ x ∧ 0 < t ∧ x+2*t ≤ 10*2^k ∧
      (2*(t:ℝ))^2 ≤ 2^k * B k ∧ n ≤ p x ∧ p x < p (x+t) ∧ p (x+t) < p (x+2*t) := by
  obtain ⟨q,hi,hh,eq⟩ := Outward.extend hp h
  obtain ⟨k,hk,x,t,hx,ht,hu,hw,hn,h₁,h₂⟩ :=
    Outward.weighted hi hh hB hs A (2*n)
  simp only [eq] at hn h₁ h₂
  exact ⟨k,hk,x,t,hx,ht,hu,hw,by omega,by omega,by omega⟩

end Erdos195

import Erdos195.ShortResult

/-! # The short-triple estimate also applies on the natural numbers -/

namespace Erdos195

/-- Only the behavior of the given injection on ℕ is constrained.
In particular no two-sided avoidance assumption is needed. -/
theorem short_nat {p : ℕ → ℕ} (hp : Function.Injective p)
    (h : ∀ a t : ℕ, 0 < t →
      ¬ ((p a < p (a+t) ∧ p (a+t) < p (a+2*t) ∧ p (a+2*t) < p (a+3*t)) ∨
         (p (a+3*t) < p (a+2*t) ∧ p (a+2*t) < p (a+t) ∧ p (a+t) < p a)))
    {B : ℕ → ℝ} (hB : ∀ i, 0 < B i) (hs : Summable (fun i => 1/B i)) (A n : ℕ) :
    ∃ k : ℕ, A ≤ k ∧ ∃ x j : ℕ, 2^k ≤ x ∧ x+2*2^j ≤ 10*2^k ∧
      (2:ℝ)*2^j ≤ ((k:ℝ)+1) * B k ∧ n ≤ p x ∧ n ≤ p (x+2*2^j) ∧
      Short.Chain (p x) (p (x+2^j)) (p (x+2*2^j)) := by
  let q : Ranking := fun i => if 0 ≤ i then 2*p i.toNat else 2*i.natAbs+1
  have hi : Function.Injective q := by
    intro i j he
    unfold q at he
    split_ifs at he
    · have := hp (show p i.toNat = p j.toNat by omega)
      omega
    all_goals omega
  obtain ⟨k,hk,h₁|h₂⟩ := Short.three_or_four hi hB hs A (2*n)
  · obtain ⟨x,j,hx,hu,hw,ha,hb,hc⟩ := h₁
    simp only [q,Int.natCast_nonneg,↓reduceIte,Int.toNat_natCast,Short.Chain] at ha hb hc
    exact ⟨k,hk,x,j,hx,hu,hw,by omega,by omega,by unfold Short.Chain; omega⟩
  obtain ⟨a,t,_,_,_,_,_,⟨ha,_⟩,⟨hb,_⟩,_,h₁,h₂,h₃⟩ := h₂
  have : (0:ℤ) < 2^k := by positivity
  have hn : t ≠ 0 := by rintro rfl; simp at h₁
  have e (x : ℤ) (hx : 0 ≤ x) : q x = 2*p x.toNat := ite_eq_left hx
  rw [e a (by omega),e (a+t) (by omega)] at h₁
  rw [e (a+t) (by omega),e (a+2*t) (by omega)] at h₂
  rw [e (a+2*t) (by omega),e (a+3*t) (by omega)] at h₃
  exfalso
  rcases lt_or_gt_of_ne hn with ht|ht
  · apply h (a+3*t).toNat (-t).toNat (by omega)
    rw [show (a+3*t).toNat + (-t).toNat = (a+2*t).toNat by omega,
        show (a+3*t).toNat + 2*(-t).toNat = (a+t).toNat by omega,
        show (a+3*t).toNat + 3*(-t).toNat = a.toNat by omega]
    exact .inr ⟨by omega,by omega,by omega⟩
  · apply h a.toNat t.toNat (by omega)
    rw [show a.toNat + t.toNat = (a+t).toNat by omega,
        show a.toNat + 2*t.toNat = (a+2*t).toNat by omega,
        show a.toNat + 3*t.toNat = (a+3*t).toNat by omega]
    exact .inl ⟨by omega,by omega,by omega⟩

end Erdos195

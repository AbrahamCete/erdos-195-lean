import Erdos195.Spindle

/-! # The same odd part and sign recur on arbitrarily fine subgrids -/

namespace Erdos195

/-- At each relative aperture there is a uniform finite menu of signed
odd factors. In any fixed grid a single member works at unbounded
exponents, arbitrarily late, and in every dyadic subgrid through r. -/
theorem fixed_inward (K : ℕ) :
    ∃ C : ℤ, 0 < C ∧ ∀ {p : Ranking}, Function.Injective p → FourFree p →
    ∀ r d : ℤ, 0 < d → ∃ z : ℤ, |z| ≤ C ∧ z%2 = 1 ∧
    ∀ B n m : ℕ, ∃ (x : ℤ) (k : ℕ), m ≤ k ∧ d*2^m ∣ x-r ∧
      let t := d*2^k*z
      ((0 < t ∧ (B:ℤ) < x ∧ 2*(K:ℤ)*t ≤ x) ∨
       (t < 0 ∧ x < -(B:ℤ) ∧ x ≤ 2*(K:ℤ)*t)) ∧
      n ≤ p (x+2*t) ∧ p (x+2*t) < p (x+t) ∧ p (x+t) < p x := by
  obtain ⟨C,hC,h⟩ := Inward.narrow K
  refine ⟨C,hC,?_⟩
  intro p hp hf r d hd
  let P (z : ℤ) (i : ℕ) := ∃ (x : ℤ) (k : ℕ), i ≤ k ∧ d*2^i ∣ x-r ∧
    let t := d*2^k*z
    ((0 < t ∧ (i:ℤ) < x ∧ 2*(K:ℤ)*t ≤ x) ∨
     (t < 0 ∧ x < -(i:ℤ) ∧ x ≤ 2*(K:ℤ)*t)) ∧
    i ≤ p (x+2*t) ∧ p (x+2*t) < p (x+t) ∧ p (x+t) < p x
  have hw (i : ℕ) : ∃ z : ℤ, |z| ≤ C ∧ z%2 = 1 ∧ P z i := by
    have hh : 0 < d*2^i := by positivity
    obtain ⟨x,t,hx,ht,hg,hm⟩ := h hp hf r _ hh i i
    obtain ⟨z,hz,ho,j,he⟩ := ht.odd (by omega)
    refine ⟨z,hz,ho,x,i+j,by omega,hx,?_⟩
    dsimp only
    rw [show d*2^(i+j)*z = d*2^i*t by rw [he,pow_add]; ring]
    refine ⟨hg.imp (fun a => ⟨mul_pos hh a.1,a.2⟩)
      (fun a => ⟨mul_neg_of_pos_of_neg hh a.1,a.2⟩),hm⟩
  obtain ⟨z,hz,ho,hr⟩ := Inward.recur hw
  refine ⟨z,hz,ho,?_⟩
  intro B n m
  obtain ⟨i,hi,x,k,hk,hx,hq,ht,hu⟩ := hr (max m (max B n))
  exact ⟨x,k,by omega,dvd_trans (mul_dvd_mul_left d (pow_dvd_pow _ (by omega : m ≤ i))) hx,
    hq.imp (fun a => ⟨a.1,by omega,a.2.2⟩) (fun a => ⟨a.1,by omega,a.2.2⟩),by omega,hu⟩

end Erdos195

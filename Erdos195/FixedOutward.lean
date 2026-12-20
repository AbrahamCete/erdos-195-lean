import Erdos195.OutwardAnchors
import Erdos195.Outward
import Erdos195.Spindle

/-!
# An odd part from a linearly bounded list recurs on every ray

Both the exponent of two and the alignment to the starting grid can
be made arbitrarily high, at arbitrarily late times.
-/

namespace Erdos195

namespace Outward

open Inward

variable {p : Ranking}

theorem menu (K : ℕ) : width (4*K) 2 ≤ 2^53*((K:ℤ)+1) := by
  have hh := span_upper (4*K)
  unfold width
  push_cast at hh
  rw [show (2:ℤ)^53 = 9007199254740992 by decide]
  omega

theorem single (hp : Function.Injective p) (h : Against p) (K B n : ℕ) :
    ∃ x t : ℤ, (B:ℤ) < x ∧ 0 < t ∧ ThinStep (width (4*K) 2) t ∧
      2*(K:ℤ)*t ≤ x ∧ n ≤ p x ∧ p x < p (x+t) ∧ p (x+t) < p (x+2*t) := by
  obtain ⟨L,hl⟩ := radius hp n
  let V : ℤ := B+L+1
  have hh := mobile hp h (show 1 ≤ V by unfold V; omega) (4*K)
  unfold Stalled at hh
  push Not at hh
  obtain ⟨x,t,hx,ht,hw,he,h₁,h₂,_⟩ := hh
  unfold V at hx
  push_cast at hw
  rw [show 4*(K:ℤ)*(2*t) = 4*(2*(K:ℤ)*t) by ring] at hw
  exact ⟨x,t,by omega,ht,he,by omega,hl _ (by omega),h₁,h₂⟩

theorem fixed (hp : Function.Injective p) (h : Against p) (K : ℕ) :
    ∃ z : ℤ, 0 < z ∧ z ≤ 2^53*((K:ℤ)+1) ∧ z%2 = 1 ∧
    ∀ B n m : ℕ, ∃ (x : ℤ) (k : ℕ), (B:ℤ) < x ∧ m ≤ k ∧ 2^m ∣ x ∧
      let t := 2^k*z
      2*(K:ℤ)*t ≤ x ∧ n ≤ p x ∧ p x < p (x+t) ∧ p (x+t) < p (x+2*t) := by
  let P (z : ℤ) (i : ℕ) := 0 < z ∧ ∃ (x : ℤ) (k : ℕ), (i:ℤ) < x ∧
    i ≤ k ∧ 2^i ∣ x ∧
    let t := 2^k*z
    2*(K:ℤ)*t ≤ x ∧ i ≤ p x ∧ p x < p (x+t) ∧ p (x+t) < p (x+2*t)
  have hw (i : ℕ) : ∃ z : ℤ, |z| ≤ width (4*K) 2 ∧ z%2 = 1 ∧ P z i := by
    let q : Ranking := fun i' => p (2^i*i')
    have hd : (0:ℤ) < 2^i := by positivity
    have hi : Function.Injective q := fun _ _ he => mul_left_cancel₀ hd.ne' (hp he)
    have hh : Against q := by
      intro a t ha ht
      unfold q
      rw [show 2^i*(a+3*t) = 2^i*a+3*(2^i*t) by ring,
        show 2^i*(a+2*t) = 2^i*a+2*(2^i*t) by ring,mul_add]
      exact h _ _ (mul_nonneg hd.le ha) (mul_pos hd ht)
    obtain ⟨x,t,hx,ht,he,hs,hn,h₁,h₂⟩ := single hi hh K i i
    obtain ⟨z,hz,ho,j,rfl⟩ := he.odd ht.ne'
    have hpos : 0 < z := pos_of_mul_pos_right ht (by positivity)
    have hb : (i:ℤ) < 2^i*x := hx.trans_le (le_mul_of_one_le_left (by omega) (by omega))
    refine ⟨z,hz,ho,hpos,2^i*x,i+j,hb,by omega,dvd_mul_right _ _,?_⟩
    dsimp only
    unfold q at h₁ h₂
    rw [show 2^i*(x+2^j*z) = 2^i*x+2^(i+j)*z by rw [pow_add]; ring] at h₁ h₂
    rw [show 2^i*(x+2*(2^j*z)) = 2^i*x+2*(2^(i+j)*z) by rw [pow_add]; ring] at h₂
    exact ⟨by rw [show 2*(K:ℤ)*(2^(i+j)*z) = 2^i*(2*(K:ℤ)*(2^j*z)) by rw [pow_add]; ring]
              exact mul_le_mul_of_nonneg_left hs hd.le,hn,h₁,h₂⟩
  obtain ⟨z,hz,ho,hr⟩ := recur hw
  have hpz := (hr 0).choose_spec.2.1
  rw [abs_of_pos hpz] at hz
  refine ⟨z,hpz,hz.trans (menu K),ho,?_⟩
  intro B n m
  obtain ⟨i,hi,_,x,k,hx,hk,hd,hs,hn,hu⟩ := hr (max m (max B n))
  exact ⟨x,k,by omega,by omega,dvd_trans (pow_dvd_pow _ (by omega : m ≤ i)) hd,
    hs,by omega,hu⟩

end Outward

/-- An arbitrary affine ray, either direction. -/
theorem fixed_outward {p : Ranking} (hp : Function.Injective p) (h : FourFree p)
    (r : ℤ) {d : ℤ} (hd : d ≠ 0) (K : ℕ) :
    ∃ z : ℤ, 0 < z ∧ z ≤ 2^53*((K:ℤ)+1) ∧ z%2 = 1 ∧
    ∀ B n m : ℕ, ∃ (x : ℤ) (k : ℕ), (B:ℤ) < x ∧ m ≤ k ∧ 2^m ∣ x ∧
      let t := 2^k*z
      2*(K:ℤ)*t ≤ x ∧ n ≤ p (r+d*x) ∧ p (r+d*x) < p (r+d*(x+t)) ∧
        p (r+d*(x+t)) < p (r+d*(x+2*t)) :=
  Outward.fixed (affine_inj hp r hd) (Outward.against (affine_fourFree h r d)) K

end Erdos195

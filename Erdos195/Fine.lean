import Erdos195.Inward

/-!
# Inward triples of width at most x^(1/2+ε)

For each base r there is one sign working simultaneously for every
modulus, every aperture, every spatial bound, and every time cut.
The proof is conditional on four-freeness, not on any special
description of the ranking or on a quantitative growth hypothesis.
-/

namespace Erdos195

theorem Inward.View.impossible {K : ℕ} (v : Inward.View K) (hl : v.limit = 0) : False := by
  obtain ⟨_,u⟩ := Inward.View.charge_exists K
  exact Inward.View.impossible_with u v (Or.inl hl)

/-- Both the linear and power bounds hold simultaneously, and the
power bound holds at every lower precision as well. -/
theorem near_inward {p : Ranking} (hp : Function.Injective p) (h : FourFree p)
    (r d : ℤ) (hd : 0 < d) (K B n : ℕ) :
    ∃ x t : ℤ, d ∣ x-r ∧ d ∣ t ∧
      ((0 < t ∧ (B:ℤ) < x ∧ 2*(K:ℤ)*t ≤ x ∧
          ∀ m : ℕ, m ≤ K → (2*t)^(2*m) ≤ x^(m+1)) ∨
       (t < 0 ∧ x < -(B:ℤ) ∧ x ≤ 2*(K:ℤ)*t ∧
          ∀ m : ℕ, m ≤ K → (2*(-t))^(2*m) ≤ (-x)^(m+1))) ∧
      n ≤ p (x+2*t) ∧ p (x+2*t) < p (x+t) ∧ p (x+t) < p x := by
  obtain ⟨L,hl⟩ := radius hp n
  let V : ℤ := B+L+1
  by_contra hn
  refine Inward.View.impossible (K := 4*K+1) {
    p := fun i => p (r+d*i)
    inj := affine_inj hp r hd.ne'
    free := affine_fourFree h r d
    u := fun i => r+d*i
    d := d
    step := hd
    add := fun _ _ => by ring
    V := V
    pos := by unfold V; omega
    limit := 0
    select := Or.inl rfl
    ban := ?_ } rfl
  intro a t hz h₁ h₂
  simp only [Inward.Zone,Inward.Test,ite_true] at hz
  rw [show r+d*(a+2*t) = r+d*a+2*(d*t) by ring] at hz h₁
  rw [show r+d*(a+t) = r+d*a+d*t by ring] at h₁ h₂
  rw [show ((4*K+1:ℕ):ℤ)*(r+d*a+2*(d*t)-(r+d*a)) = 4*(2*(K:ℤ)*(d*t))+2*(d*t) by
    push_cast; ring] at hz
  apply hn
  refine ⟨r+d*a,d*t,⟨a,by ring⟩,dvd_mul_right _ _,?_,hl _ ?_,h₁,h₂⟩
  · unfold V at hz
    rcases hz with h' | h'
    · have := mul_pos hd h'.1
      refine Or.inl ⟨this,by omega,by omega,fun m hm => ?_⟩
      have hw := h'.2.2.2.resolve_left (by omega) m (by omega)
      rwa [add_sub_cancel_left] at hw
    · have := mul_neg_of_pos_of_neg hd h'.1
      refine Or.inr ⟨this,by omega,by omega,fun m hm => ?_⟩
      have hw := h'.2.2.2.resolve_left (by omega) m (by omega)
      rwa [show -(r+d*a+2*(d*t))- -(r+d*a) = 2*(-(d*t)) by omega] at hw
  · unfold V at hz
    rcases hz with h' | h'
    · have := mul_pos hd h'.1
      omega
    · have := mul_neg_of_pos_of_neg hd h'.1
      omega

/-- A single sign and arbitrary precision. Increasing d by a multiple
also forces the step and the distance from zero to grow independently. -/
theorem near_ray {p : Ranking} (hp : Function.Injective p) (h : FourFree p) (r : ℤ) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ (d : ℤ), 0 < d → ∀ K B n : ℕ,
      ∃ x t : ℤ, d ∣ x-r ∧ d ∣ t ∧ 0 < s*t ∧ (B:ℤ) < s*x ∧
        2*(K:ℤ)*(s*t) ≤ s*x ∧ (2*(s*t))^(2*K) ≤ (s*x)^(K+1) ∧
        n ≤ p (x+2*t) ∧
        p (x+2*t) < p (x+t) ∧ p (x+t) < p x := by
  by_contra hn
  push Not at hn
  obtain ⟨d,hd,K,B,n,hd'⟩ := hn 1 (Or.inl rfl)
  obtain ⟨e,he,J,C,m,he'⟩ := hn (-1) (Or.inr rfl)
  obtain ⟨x,t,hx,ht,hz,h₁,h₂,h₃⟩ :=
    near_inward hp h r (d*e) (mul_pos hd he) (max K J) (max B C) (max n m)
  rcases hz with h' | h'
  · have := mul_le_mul_of_nonneg_right
      (show 2*(K:ℤ) ≤ 2*((max K J:ℕ):ℤ) by omega) h'.1.le
    have := hd' x t ((dvd_mul_right _ _).trans hx) ((dvd_mul_right _ _).trans ht)
      (by omega) (by omega) (by rw [one_mul]; omega)
      (by simpa only [one_mul] using h'.2.2.2 K (le_max_left _ _)) (by omega) h₂
    omega
  · have := mul_le_mul_of_nonpos_right
      (show 2*(J:ℤ) ≤ 2*((max K J:ℕ):ℤ) by omega) h'.1.le
    have := he' x t ((dvd_mul_left _ _).trans hx) ((dvd_mul_left _ _).trans ht)
      (by omega) (by omega) (by rw [neg_one_mul,mul_neg]; omega)
      (by simpa only [neg_one_mul] using h'.2.2.2 J (le_max_right _ _)) (by omega) h₂
    omega

/-- At each positive aperture, the whole triple is inside a
multiplicative window of relative width at most 1/K. -/
theorem fine_inward {p : Ranking} (hp : Function.Injective p) (h : FourFree p)
    (r d : ℤ) (hd : 0 < d) (K B n : ℕ) :
    ∃ x t : ℤ, d ∣ x-r ∧ d ∣ t ∧
      ((0 < t ∧ (B:ℤ) < x ∧ 2*(K:ℤ)*t ≤ x) ∨
       (t < 0 ∧ x < -(B:ℤ) ∧ x ≤ 2*(K:ℤ)*t)) ∧
      n ≤ p (x+2*t) ∧ p (x+2*t) < p (x+t) ∧ p (x+t) < p x := by
  obtain ⟨x,t,hx,ht,hz,h'⟩ := near_inward hp h r d hd K B n
  exact ⟨x,t,hx,ht,hz.imp (fun a => ⟨a.1,a.2.1,a.2.2.1⟩)
    (fun a => ⟨a.1,a.2.1,a.2.2.1⟩),h'⟩

/-- A single sign and arbitrary precision. Increasing d by a multiple
also forces the step and the distance from zero to grow independently. -/
theorem fine_ray {p : Ranking} (hp : Function.Injective p) (h : FourFree p) (r : ℤ) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ (d : ℤ), 0 < d → ∀ K B n : ℕ,
      ∃ x t : ℤ, d ∣ x-r ∧ d ∣ t ∧ 0 < s*t ∧ (B:ℤ) < s*x ∧
        2*(K:ℤ)*(s*t) ≤ s*x ∧ n ≤ p (x+2*t) ∧
        p (x+2*t) < p (x+t) ∧ p (x+t) < p x := by
  obtain ⟨s,hs,hh⟩ := near_ray hp h r
  refine ⟨s,hs,fun d hd K B n => ?_⟩
  obtain ⟨x,t,hx,ht,h₁,h₂,h₃,_,h₄⟩ := hh d hd K B n
  exact ⟨x,t,hx,ht,h₁,h₂,h₃,h₄⟩

end Erdos195

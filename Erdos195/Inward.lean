import Erdos195.InwardStart
import Erdos195.Radial

/-!
# Unavoidable inward triples in an aperture of five

Each fixed affine lattice of a four-term-free ranking has arbitrarily
late ordered triples proceeding *towards* the origin, entirely on a
strict ray. The larger magnitude is at most five times the smaller.
-/

namespace Erdos195

private theorem negate_bit {a j k : ℤ} (he : a%2 = j) (hn : j ≠ k) : -a%2 ≠ k := by
  omega

theorem Inward.View.impossible_with {K w : ℕ} (u : Inward.View.Charge K w)
    (v : Inward.View K) (allow : v.Allows (load w)) : False := by
  classical
  obtain ⟨j,hj⟩ := v.settled
  obtain ⟨k,hk⟩ := v.flip.settled
  have hn : j ≠ k := fun he => hj.opposite (he.symm ▸ hk)
  have he := hj.bit
  have he' := hk.bit
  obtain ⟨T,_,ht⟩ := hj.prepare u allow
  obtain ⟨U,_,hu⟩ := hk.prepare u allow
  let M := max T U
  have h₁ : T ≤ M := le_max_left _ _
  have h₂ : U ≤ M := le_max_right _ _
  let Q (n : ℕ) := (∃ b, v.p b = n ∧ M ≤ v.u b ∧ b%2 ≠ j) ∨
    (∃ b, v.flip.p b = n ∧ M ≤ v.flip.u b ∧ b%2 ≠ k)
  have hex : ∃ n, Q n := by
    obtain ⟨b,hb,i,hi⟩ := v.unbounded k 2 M (by decide)
    exact ⟨v.p b,Or.inl ⟨b,rfl,hb,by omega⟩⟩
  rcases Nat.find_spec hex with ⟨b,hb,hm,hp⟩ | ⟨b,hb,hm,hp⟩
  · apply ht b (h₁.trans hm) hp
    intro a ha heq
    by_contra! h
    apply Nat.find_min hex (m := v.p a) (by omega)
    refine Or.inr ⟨-a,?_,?_,negate_bit heq hn⟩
    · change v.p (- -a) = _
      rw [neg_neg]
    · change M ≤ -v.u (- -a)
      rw [neg_neg]; omega
  · apply hu b (h₂.trans hm) hp
    intro a ha heq
    by_contra! h
    apply Nat.find_min hex (m := v.flip.p a) (by omega)
    change -v.u (-a) < _ at h
    exact Or.inl ⟨-a,rfl,by omega,negate_bit heq hn.symm⟩

/-- Under the four-free hypothesis, the first point of the triple alone
is later than any prescribed cut. The step has either sign, is a nonzero
multiple of `d`, and the innermost point is at least `B` from the origin. -/
theorem inward_triples {p : Ranking} (hp : Function.Injective p) (h : FourFree p)
    (r d : ℤ) (hd : 0 < d) (B n : ℕ) :
    ∃ x t : ℤ, d ∣ x-r ∧ d ∣ t ∧
      ((0 < t ∧ (B:ℤ) < x ∧ x+2*t ≤ 5*x) ∨ (t < 0 ∧ x < -(B:ℤ) ∧ 5*x ≤ x+2*t)) ∧
      n ≤ p (x+2*t) ∧ p (x+2*t) < p (x+t) ∧ p (x+t) < p x := by
  obtain ⟨L,hl⟩ := radius hp n
  let V : ℤ := B+L+1
  by_contra hn
  refine Inward.View.impossible_with Inward.View.wide_charge {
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
    ban := ?_ } (Or.inl rfl)
  intro a t hz h₁ h₂
  simp only [Inward.Zone, Inward.Test, Inward.Cap, ite_true, true_or, and_true, Nat.cast_zero,zero_mul,zero_add] at hz
  rw [show r+d*(a+2*t) = r+d*a+2*(d*t) by ring] at hz h₁
  rw [show r+d*(a+t) = r+d*a+d*t by ring] at h₁ h₂
  apply hn
  refine ⟨r+d*a,d*t,⟨a,by ring⟩,dvd_mul_right _ _,?_,hl _ ?_,h₁,h₂⟩
  · unfold V at hz
    rcases hz with h' | h'
    · exact Or.inl ⟨mul_pos hd h'.1,by omega,h'.2.2⟩
    · exact Or.inr ⟨mul_neg_of_pos_of_neg hd h'.1,by omega,h'.2.2⟩
  · unfold V at hz
    rcases hz with h' | h'
    · have := mul_pos hd h'.1
      omega
    · have := mul_neg_of_pos_of_neg hd h'.1
      omega

/-- The same sign works simultaneously for every grid spacing at a
fixed base point, and for arbitrarily large times and distances. -/
theorem inward_ray {p : Ranking} (hp : Function.Injective p) (h : FourFree p) (r : ℤ) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ (d : ℤ), 0 < d → ∀ B n : ℕ,
      ∃ x t : ℤ, d ∣ x-r ∧ d ∣ t ∧ 0 < s*t ∧ (B:ℤ) < s*x ∧ s*(x+2*t) ≤ 5*(s*x) ∧
        n ≤ p (x+2*t) ∧ p (x+2*t) < p (x+t) ∧ p (x+t) < p x := by
  by_contra hn
  push Not at hn
  obtain ⟨d,hd,B,n,hd'⟩ := hn 1 (Or.inl rfl)
  obtain ⟨e,he,C,m,he'⟩ := hn (-1) (Or.inr rfl)
  obtain ⟨x,t,hx,ht,hz,h₁,h₂,h₃⟩ :=
    inward_triples hp h r (d*e) (mul_pos hd he) (max B C) (max n m)
  rcases hz with h' | h'
  · have := hd' x t ((dvd_mul_right _ _).trans hx) ((dvd_mul_right _ _).trans ht)
      (by omega) (by omega) (by omega) (by omega) h₂
    omega
  · have := he' x t ((dvd_mul_left _ _).trans hx) ((dvd_mul_left _ _).trans ht)
      (by omega) (by omega) (by omega) (by omega) h₂
    omega

end Erdos195

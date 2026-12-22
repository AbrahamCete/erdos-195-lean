import Erdos195.SpanRaw

/-! # A strict power saving on any prescribed sublattice -/

namespace Erdos195.Span
open Surge Tide

/-- All tests use physical coordinates. The logarithmic price and the
multiplier are charged *on the step itself*, before taking powers. -/
structure Hit (p : Ranking) (K : ℕ) (s r d : ℤ) (a : ℕ → ℕ) (J N : ℕ) (L : ℤ)
    (j : ℕ) (x t : ℤ) : Prop where
  mesh : J ≤ j
  base : d ∣ x-r
  stride : d*2^j ∣ t
  dist : 0 < s*x
  forward : 0 < s*t
  cost : Short K (s*x) (L*2^(a j)*(s*t))
  late : N ≤ p (x+2*t)
  back : Desc p x t

variable {p : Ranking} {K J N j : ℕ} {a : ℕ → ℕ} {s r d L x t : ℤ}

private theorem choose_sign (h : 0 < x*t) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ s*x=|x| ∧ s*t=|t| ∧ 0 < s*t := by
  rcases mul_pos_iff.mp h with ⟨hx,ht⟩|⟨hx,ht⟩
  · exact ⟨1,.inl rfl,by rw [one_mul,abs_of_pos hx],by rw [one_mul,abs_of_pos ht],by simpa⟩
  · exact ⟨-1,.inr rfl,by rw [neg_one_mul,abs_of_neg hx],by rw [neg_one_mul,abs_of_neg ht],
      by omega⟩

theorem Hit.height (h : Hit p K s r d a J N L j x t) (hk : 0 < K) (hL : 1 ≤ L) :
    L*2^(a j)*(d*2^j) ≤ s*x :=
  (mul_le_mul_of_nonneg_left (Int.le_of_dvd h.forward (dvd_mul_of_dvd_right h.stride _))
    (by positivity)).trans (h.cost.bound hk h.dist)

theorem lattice (hp : Function.Injective p) (h4 : FourFree p) (hk : threshold ≤ K)
    (r d : ℤ) (hd : 0 < d) (ha : Cheap a) (J N : ℕ) (hL : 1 ≤ L) :
    ∃ (s : ℤ) (j : ℕ) (x t : ℤ), (s=1 ∨ s= -1) ∧ Hit p K s r d a J N L j x t := by
  obtain ⟨B,hB⟩ := radius hp N
  let q := d*2^J
  let F : ℤ := 2*L*q + 2*(|r|+B+1)
  have hq : 0 < q := by unfold q;positivity
  have hr := abs_nonneg r
  have hf : 0 < 2*L*q := by positivity
  have hF : 1 ≤ F := by unfold F;omega
  obtain ⟨i,x,t,ht,he,hc,h⟩ := raw (affine_inj hp r hq.ne') (affine_fourFree h4 r q)
    hk (Branch.cheap_shift ha J) hF
  obtain ⟨s,hs,hx,hg,hu⟩ := choose_sign ht
  have ht' : 1 ≤ |t| := by omega
  have hx' : 1 ≤ |x| := by
    have hne : x ≠ 0 := left_ne_zero_of_mul ht.ne'
    rw [abs_eq_max_neg];omega
  have hw : F ≤ |x| :=
    (le_mul_of_one_le_right (by omega) (Branch.Grid.step (k := a (i+J)))).trans
      ((le_mul_of_one_le_right (by positivity) ht').trans
        (hc.bound (by unfold threshold at hk;omega) hx'))
  have hh : |x| ≤ 2*(s*(r+q*x)) := by
    have := le_mul_of_one_le_left (abs_nonneg x) (show 1 ≤ q by omega)
    rw [mul_add,mul_left_comm s q,hx]
    have : -|r| ≤ s*r := by rcases hs with rfl|rfl <;> rw [abs_eq_max_neg] <;> omega
    unfold F at hw;omega
  have hp' : 0 < s*(q*t) := by rw [mul_left_comm];exact mul_pos hq hu
  refine ⟨s,i+J,r+q*x,q*t,hs,by omega,⟨2^J*x,by unfold q;ring⟩,
    ?_,by omega,hp',?_,hB _ ?_,?_⟩
  · obtain ⟨u,rfl⟩ := he
    exact ⟨u,by unfold q;rw [pow_add];ring⟩
  · apply Short.half _ (abs_nonneg x) hh
    apply hc.weaken (by positivity) _ (abs_nonneg x) le_rfl
    rw [mul_left_comm s q,hg]
    linarith [mul_le_mul_of_nonneg_right (show 2*L*q ≤ F by unfold F;omega)
      (by positivity : 0 ≤ (2:ℤ)^(a (i+J))*|t|)]
  · have hh' : (B:ℤ) ≤ s*(r+q*x+2*(q*t)) := by
      rw [mul_add s _ (2*(q*t)),mul_left_comm s 2];unfold F at hw;omega
    have : (B:ℤ) ≤ |r+q*x+2*(q*t)| := by
      rcases hs with rfl|rfl <;> rw [abs_eq_max_neg] <;> omega
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  · unfold Desc at *
    simpa only [show r+q*(x+2*t)=r+q*x+2*(q*t) by ring,
      show r+q*(x+t)=r+q*x+q*t by ring] using h

end Erdos195.Span

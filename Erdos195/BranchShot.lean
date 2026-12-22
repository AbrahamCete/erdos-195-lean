import Erdos195.BranchRate

/-! # Priced inward triples at every anchor and on every lattice -/

namespace Erdos195.Branch
open Surge Tide

/-- All distances, steps and times are in the original coordinates.
The sign is specified externally. A single shot can meet many demands. -/
structure Shot (p : Ranking) (s r d C : ℤ) (a : ℕ → ℕ) (J B n j : ℕ) (x t : ℤ) :
    Prop where
  mesh : J ≤ j
  base : d ∣ x-r
  stride : d*2^j ∣ t
  large : (B:ℤ)*2^j ≤ s*x
  price : (2:ℤ)^(a j) ≤ s*x
  cost : t*t ≤ C*2^j*(s*x)
  forward : 0 < s*t
  late : n ≤ p (x+2*t)
  back : Desc p x t

variable {p : Ranking} {r d : ℤ} {a : ℕ → ℕ} {J B n : ℕ}

private theorem choose_sign {x t : ℤ} (h : 0 < x*t) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ s*x=|x| ∧ 0 < s*t := by
  rcases mul_pos_iff.mp h with ⟨hx,ht⟩|⟨hx,ht⟩
  · exact ⟨1,.inl rfl,by rw [one_mul,abs_of_pos hx],by simpa⟩
  · exact ⟨-1,.inr rfl,by rw [neg_one_mul,abs_of_neg hx],by omega⟩

private theorem scale_cost {q x t y : ℤ} {i : ℕ} (hq : q=d*2^J) (hd : 0 < d)
    (h : q*|x| ≤ 2*y) (hc : t*t ≤ 10^21*2^i*|x|) :
    q*t*(q*t) ≤ (2*10^21*d)*2^(i+J)*y := by
  have hp : 0 < q := by rw [hq];positivity
  rw [show (2*10^21*d)*2^(i+J)*y = q*(10^21*2^i)*(2*y) by rw [hq,pow_add];ring]
  exact le_trans (show q*t*(q*t) ≤ q*(10^21*2^i)*(q*|x|) by
    linarith [mul_le_mul_of_nonneg_left hc (mul_self_nonneg q)])
    (mul_le_mul_of_nonneg_left h (by positivity))

theorem lattice (hp : Function.Injective p) (h4 : FourFree p) (r d : ℤ) (hd : 0 < d)
    (ha : Cheap a) (J B n : ℕ) :
    ∃ (s : ℤ) (j : ℕ) (x t : ℤ), (s=1 ∨ s= -1) ∧
      Shot p s r d (2*10^21*d) a J B n j x t := by
  obtain ⟨L,hL⟩ := radius hp n
  let q := d*2^J
  let X : ℤ := 2*((B:ℤ)+L+|r|+1)
  have hq : 0 < q := by unfold q;positivity
  have := abs_nonneg r
  have hX : 1 ≤ X := by unfold X;omega
  obtain ⟨i,x,t,hl,hr,ht,he,hc,h⟩ := raw (affine_inj hp r hq.ne')
    (affine_fourFree h4 r q) (cheap_shift ha J) X hX
  obtain ⟨s,hs,hx,hf⟩ := choose_sign ht
  have hz : X ≤ |x| := (le_mul_of_one_le_right (by omega) (Grid.step (k := i))).trans hl
  have hw : q*|x| ≤ 2*(s*(r+q*x)) := by
    have := le_mul_of_one_le_left (abs_nonneg x) (show 1 ≤ q by omega)
    rw [mul_add,mul_left_comm s q,hx]
    have : -|r| ≤ s*r := by rcases hs with rfl|rfl <;> rw [abs_eq_max_neg] <;> omega
    unfold X at hz
    omega
  have hp' : 0 < s*(q*t) := by rw [mul_left_comm];exact mul_pos hq hf
  have hL' := le_mul_of_one_le_left (abs_nonneg x) (show 1 ≤ q by omega)
  refine ⟨s,i+J,r+q*x,q*t,hs,by omega,⟨2^J*x,by unfold q;ring⟩,
    ?_,?_,?_,scale_cost rfl hd hw hc,hp',hL _ ?_,?_⟩
  · obtain ⟨u,rfl⟩ := he
    exact ⟨u,by unfold q;rw [pow_add];ring⟩
  · have hb := mul_le_mul_of_nonneg_right (show 2*(B:ℤ) ≤ X by unfold X;omega)
      (by positivity : 0 ≤ (2:ℤ)^i)
    have hq' := le_mul_of_one_le_left (by positivity : 0 ≤ (2:ℤ)^J) (show 1 ≤ d by omega)
    have hh := mul_le_mul_of_nonneg_right hq' (abs_nonneg x)
    change 2^J*|x| ≤ q*|x| at hh
    rw [pow_add]
    linarith [mul_le_mul_of_nonneg_left (hb.trans hl) (by positivity : 0 ≤ (2:ℤ)^J)]
  · have := mul_le_mul_of_nonneg_right (show 2 ≤ X by unfold X;omega)
      (by positivity : 0 ≤ (2:ℤ)^(a (i+J)))
    omega
  · have hhh : (L:ℤ) ≤ s*(r+q*x+2*(q*t)) := by
      rw [mul_add s _ (2*(q*t)),mul_left_comm s 2];unfold X at hz;omega
    have : (L:ℤ) ≤ |r+q*x+2*(q*t)| := by
      rcases hs with rfl|rfl <;> rw [abs_eq_max_neg] <;> omega
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  · unfold Desc at *
    simpa only [show r+q*(x+2*t)=r+q*x+2*(q*t) by ring,
      show r+q*(x+t)=r+q*x+q*t by ring] using h

end Erdos195.Branch

import Erdos195.JettyCode

/-! # A fixed odd factor and a bounded total number of exceptions -/

namespace Erdos195.Jetty
open Filter Swell

/-- On reading y, the tested column is c+e*y. An odd e is an arbitrary
affine change of dyadic coordinates, independent of the physical lattice. -/
def Repeats (p : Ranking) (a : Code) (r d c e z : ℤ) :=
  ∀ J L T : ℕ, ∃ (j : ℕ) (y : ℤ), J ≤ j ∧
    40*a.rule.misses (j/40) (c+e*y) ≤ credit ∧ swath p r d z L T j y

variable {a : Code} {p : Ranking} {x r d u c e z : ℤ} {L T j k : ℕ}

theorem extend (a : Code) (hp : Function.Injective p) (h4 : FourFree p)
    (r : ℤ) (hd : 0 < d) (c : ℤ) (he : Odd e) (k : ℕ) (u : ℤ) (L T : ℕ) :
    ∃ (j : ℕ) (y z : ℤ), 40*k ≤ j ∧ (2:ℤ)^(40*k) ∣ c+e*y-u ∧ |z| ≤ 2^700 ∧ z%2=1 ∧
      40*a.rule.misses (j/40) (c+e*y) ≤ 40*a.rule.misses k u + credit ∧
      swath p r d z L T j y := by
  obtain ⟨b,hb⟩ := Reef.adjust he (40*k) (u-c)
  have hc : (2:ℤ)^(40*k) ∣ c+e*b-u := by rwa [show c+e*b-u=e*b-(u-c) by ring]
  obtain ⟨j,y,z,hj,hy,hz,ho,ht,hh⟩ := launch (a.rich.shifted (dvd_zero _) c he)
    hp h4 r d hd (dvd_mul_right 40 k) b L T
  refine ⟨j,y,z,hj,?_,hz,ho,?_,hh⟩
  · rw [show c+e*y-u=c+e*b-u+e*(y-b) by ring]
    exact dvd_add hc (dvd_mul_of_dvd_right hy _)
  have hv := a.rule.guide.zero c
  simp only [shift,zero_add,pow_zero,one_mul,hv,Nat.sub_zero] at ht
  change a.rule.cost j (c+e*y) ≤ a.rule.cost (40*k) (c+e*b) + credit at ht
  rw [a.rule.atBlock,a.rule.same hc] at ht
  unfold Reef.Rule.cost at ht
  omega

theorem fixed (a : Code) (hp : Function.Injective p) (h4 : FourFree p)
    (r : ℤ) (hd : 0 < d) (c : ℤ) (he : Odd e) :
    ∃ z, |z| ≤ 2^700 ∧ z%2 = 1 ∧ Repeats p a r d c e z := by
  have h (i : ℕ) : ∃ z, |z| ≤ 2^700 ∧ z%2 = 1 ∧
      ∃ (j : ℕ) (y : ℤ), i ≤ j ∧
        40*a.rule.misses (j/40) (c+e*y) ≤ credit ∧ swath p r d z i i j y := by
    obtain ⟨u,hu⟩ := a.rule.guide.clean i
    change a.rule.cost (40*i) u = 0 at hu
    rw [a.rule.atBlock] at hu
    obtain ⟨j,y,z,hj,_,hz,ho,hc,hw⟩ := extend a hp h4 r hd c he i u i i
    exact ⟨z,hz,ho,j,y,by omega,by omega,hw⟩
  obtain ⟨z,hz,ho,hf⟩ := Reef.palette h
  refine ⟨z,hz,ho,fun J L T => ?_⟩
  obtain ⟨i,hi,j,y,hj,hc,hw⟩ := frequently_atTop.mp hf (J+L+T)
  exact ⟨j,y,by omega,hc,weaken hw (by omega) (by omega)⟩

end Erdos195.Jetty

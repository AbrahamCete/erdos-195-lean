import Erdos195.Prefix

/-!
# A signed obstruction at the exact ratio two thirds

Use two candidate arms. If the third point in the first arm is too
early, it starts the other arm. At either exit the nominally farther
point wins by an arbitrarily large additive margin beyond ratio 3/2.
-/

namespace Erdos195.Palette

/-- `x,y` are the final two values of a frame, but `y` is earlier.
The first value lies strictly on the other ray. -/
structure Stretch (p : Ranking) (n : ℕ) (x y : ℤ) : Prop where
  size : n < x.natAbs
  late : n ≤ p y
  win : p y < p x
  margin : 3*x.natAbs+n < 2*y.natAbs
  sign : (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)
  first : n ≤ p (3*x-2*y)
  start : p (3*x-2*y) < p (2*x-y)
  endLt : p (2*x-y) < p x

variable {p : Ranking} {a b c x y L H B m r : ℤ} {n : ℕ}

theorem stretch (hi : Function.Injective p) (h : FourFree p)
    (late : ∀ t : ℤ, B ≤ t.natAbs → n ≤ p t) (hn : (n:ℤ) ≤ B)
    (hc : c = 2*b-a) (ho : (a < -B ∧ B < c) ∨ (B < a ∧ c < -B))
    (ha : p a < p b) (hb : p b < p c) : Stretch p n c (2*c-b) := by
  have hw := (two_sided hi h ha (show p b < p (2*b-a) by rwa [← hc])).2
  rw [← hc,show 3*b-2*a = 2*c-b by omega] at hw
  refine ⟨by omega,late _ (by omega),hw,by omega,by omega,?_,?_,?_⟩
  · rw [show 3*c-2*(2*c-b) = a by omega]; exact late _ (by omega)
  · rwa [show 3*c-2*(2*c-b) = a by omega,show 2*c-(2*c-b) = b by omega]
  rwa [show 2*c-(2*c-b) = b by omega]

/-- Endpoints of the old part of a residue class. -/
structure Rim (p : Ranking) (m r y L H B : ℤ) : Prop where
  left : L < -B
  right : B < H
  lr : m ∣ L-r
  hr : m ∣ H-r
  lp : p L < p y
  hp : p H < p y
  out : ∀ z, m ∣ z-r → z < L ∨ H < z → p y ≤ p z
  small : ∀ a, a.natAbs ≤ B → p a < p L ∧ p a < p H

theorem ahead (hm : 0 < m) (r t : ℤ) : ∃ x, t ≤ x ∧ x < t+m ∧ m ∣ x-r := by
  refine ⟨t+(r-t)%m,by have := Int.emod_nonneg (r-t) hm.ne'; omega,
    by have := Int.emod_lt_of_pos (r-t) hm; omega,?_⟩
  rw [show t+(r-t)%m-r = (r-t)%m-(r-t) by omega]
  exact Int.dvd_emod_sub_self

theorem rims (hi : Function.Injective p) (hm : 0 < m) (r B : ℤ) :
    ∃ T : ℕ, ∀ y, T ≤ p y → ∃ L H, Rim p m r y L H B := by
  obtain ⟨t,ht⟩ := horizon p B.natAbs
  obtain ⟨R,hR⟩ := radius hi t
  obtain ⟨l,_,hl,hc⟩ := ahead hm r (-B.natAbs-R-m-1)
  obtain ⟨u,hu,_,hd⟩ := ahead hm r (B.natAbs+R+1)
  refine ⟨p l+p u+1,fun y hy => ?_⟩
  obtain ⟨L,⟨hp,hh,hlr⟩,hL⟩ :=
    max_abs hi (p y) (fun z => z < 0 ∧ m ∣ z-r) ⟨l,by omega⟩
  obtain ⟨H,⟨hq,hk,hhr⟩,hH⟩ :=
    max_abs hi (p y) (fun z => 0 < z ∧ m ∣ z-r) ⟨u,by omega⟩
  have he := hL l (by omega) ⟨by omega,hc⟩
  have hg := hH u (by omega) ⟨by omega,hd⟩
  refine ⟨L,H,by omega,by omega,hlr,hhr,hp,hq,?_,?_⟩
  · intro z hz h
    by_contra! hzy
    rcases h with h|h
    · have := hL z hzy ⟨by omega,hz⟩
      omega
    have := hH z hzy ⟨by omega,hz⟩
    omega
  intro a ha
  have := ht a (by omega)
  exact ⟨this.trans_le (hR _ (by omega)),this.trans_le (hR _ (by omega))⟩

end Erdos195.Palette

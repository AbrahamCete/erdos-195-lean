import Erdos195.Chronology

/-! # Replenishing the inventory after descending to the fast child -/

namespace Erdos195.Cascade.View

variable {v : View} {f g h a b x y z r : ℤ} {t T H : ℕ}

theorem Stock.sample (hv : v.Fast g) (hs : v.Stock g H) :
    ∃ x, v.p x < v.n ∧ H < v.m x := by
  obtain ⟨S,hS,hn⟩ := hs
  obtain ⟨r,hr,h0,h8,h₁,_⟩ := v.pick_lifts hv.lo hv.hi S (by omega)
  change r < 8*v.w at h8
  obtain ⟨x,hx,hx',_⟩ := hn r hr (by rw [Int.emod_eq_of_lt h0 (by omega)]; exact h₁)
  exact ⟨x,hx,hx'⟩

/-- Each bad low starting point can cost at most one target residue. -/
theorem Peak.stock (hf : v.Fast f) (hy : v.Peak f y)
    (hn : v.Net t T 4) (ht : t ≤ v.p y) (hT : T < v.m y)
    (hsep : v.D = 0 ∨ 2*T < v.m y) (hH : H+T < 2*v.m y) : v.Stock f H := by
  obtain ⟨A,_,hA,_,clear,_⟩ := hf.sieve
  refine ⟨A.image (fun a => (2*y-a)%(16*v.w)),Finset.card_image_le.trans hA,?_⟩
  intro r hr hr'
  obtain ⟨a,ha,ha',i,hi⟩ := hn (2*y-r)
  norm_num at hi
  have he : 2*y-a = r+16*v.w*(-i) := by rw [hi]; ring
  have hac : a ∉ A := by
    intro h
    exact hr' (Finset.mem_image.mpr ⟨a,h,by rw [he,Int.add_mul_emod_self_left]⟩)
  have hap : a%2 = f := by rw [hi,mul_assoc]; omega
  have hc := hy.image hf hap (by omega) (by omega) (by omega) (clear _ hac)
  have := v.mag3 a y
  exact ⟨2*y-a,hc.trans_lt hy.2.1,by omega,-i,he⟩

namespace Bridge

/-- If the deep peak is early, the third term would have to be early
as well, contradicting the return-time bound. This forces an old fourth
term in the desired residue class. -/
theorem fill_early (B : v.Bridge f g h t T z b y)
    (hy : ((v.down f).down (1-g)).p y < v.p b) :
    ((v.down f).down (1-g)).Stock h (((v.down f).down (1-g)).m y+2*v.m z) := by
  let W := v.down f
  let Y := 2*y+(1-g)
  obtain ⟨A,_,hA,_,clear,_⟩ := B.hg.sieve
  refine ⟨A.image (fun a => (3*y+(1-g)-a)%(16*W.w)),Finset.card_image_le.trans hA,?_⟩
  intro r hr hr'
  obtain ⟨a,ha,ha',i,hi⟩ := (B.E.low.down f) (3*y+(1-g)-r)
  norm_num at hi
  let x := 3*y+(1-g)-a
  have hxi : x = r+16*W.w*(-i) := by unfold x; rw [hi]; ring
  have hac : a ∉ A := by
    intro ha
    apply hr'
    exact Finset.mem_image.mpr ⟨a,ha,show x%(16*W.w) = r%(16*W.w) by
      rw [hxi,Int.add_mul_emod_self_left]⟩
  have := B.peak.1
  have := B.hg.lo
  have := B.hg.hi
  have hap : a%2 = g := by rw [hi,mul_assoc]; omega
  have hYp : Y%2 ≠ g := by unfold Y; omega
  have hD : 4*v.m z+T < W.m Y := B.deep
  have h₀ := B.E.big
  have h₁ := (B.E.late.down f) Y (by change v.m z ≤ W.m Y; omega)
  change W.m a ≤ T at ha'
  change W.p Y < v.p b at hy
  have hg : Gap W.p W.D W.axis a Y :=
    .inl ⟨ha.trans h₁,by change W.m a < W.m Y; omega,
      .inr (by change 2*W.m a < W.m Y; omega)⟩
  rcases B.hg.resolve hap hYp hg B.peak.2.1 (clear a hac Y hYp) with hc | hd
  · have h₂ : W.m (2*Y-a) ≤ W.m Y + 2*v.m z := B.early (hc.trans_lt hy)
    have h₃ := W.mag3 a Y
    omega
  · have he : 3*Y-2*a = 2*x+(1-g) := by unfold Y x; ring
    have hm := W.mag4 a Y
    rw [he] at hm hd
    exact ⟨x,hd,show W.m Y+2*v.m z < W.m (2*x+(1-g)) by omega,-i,hxi⟩

/-- If the deep peak is late we can use the lifted low net instead. -/
theorem refill (B : v.Bridge f g h t T z b y) :
    ((v.down f).down (1-g)).Stock h (((v.down f).down (1-g)).m y+2*v.m z) := by
  have := B.E.big
  have := B.deep
  rcases lt_or_ge (((v.down f).down (1-g)).p y) (v.p b) with hy | hy
  · exact B.fill_early hy
  · have hs := B.extra
    exact B.peak.stock B.hh (B.low.down (1-g)) hy (by omega)
      (by change v.D = 0 ∨ _; omega) (by omega)

theorem descend (B : v.Bridge f g h t T z b y) :
    ∃ w, (v.down f).Engine g (v.p b) (2*v.m z+T) w ∧ v.m z < (v.down f).m w := by
  have := B.hg.lo
  have := B.hg.hi
  have := B.deep
  have := B.E.big
  obtain ⟨x,hx,hm⟩ := B.refill.sample B.hh
  obtain ⟨w,⟨hw,hw'⟩,hmax⟩ := (v.down f).largest (fun u => u%2 ≠ g)
    ⟨2*x+(1-g),hx,by omega⟩
  have hbound : ((v.down f).down (1-g)).m x ≤ (v.down f).m w :=
    hmax (2*x+(1-g)) hx (by omega)
  have hs := B.extra
  refine ⟨w,⟨B.hg,B.low,⟨hw',hw,hmax⟩,by omega,(by change v.D ≤ 1 ∨ _; omega),?_,
    supply_of_stock B.hg B.hh B.peak B.refill ?_ (by omega) (by omega)⟩,by omega⟩
  · intro u hu
    by_contra! hbad
    have := B.early hbad
    omega
  · intro r hr
    exact le_of_not_gt (fun hn => not_le_of_gt hr (B.early (x := 2*r+(1-g)) hn))

end Bridge

theorem Engine.grow (E : v.Engine f t T z) (n : ℕ) :
    ∃ x, v.p x < v.n ∧ v.m z+n ≤ v.m x := by
  induction n generalizing v f t T z with
  | zero => exact ⟨z,E.peak.2.1,by omega⟩
  | succ n ih =>
    obtain ⟨g,h,b,y,B⟩ := E.bridge
    obtain ⟨w,E',hw⟩ := B.descend
    obtain ⟨x,hx,hm⟩ := ih E'
    exact ⟨2*x+f,hx,show v.m z+(n+1) ≤ (v.down f).m x by omega⟩

theorem no_engine (E : v.Engine f t T z) : False := by
  obtain ⟨b,_,hmax⟩ := v.largest (fun _ => True) ⟨z,E.peak.2.1,trivial⟩
  obtain ⟨x,hx,hm⟩ := E.grow (v.m b+1)
  have := hmax x hx trivial
  omega

end Erdos195.Cascade.View

import Erdos195.ApertureGrowth

/-! # Two centres recover the missing bit, at any fixed cost -/

namespace Erdos195.Inward.View

variable {K n w : ℕ} {v : View K} {T j k b c : ℤ}

structure State (v : View K) (w n : ℕ) (T j k b c : ℤ) : Prop where
  charge : Charge K w
  phase : v.Phase j
  sub : (v.down (1-j)).Phase k
  low : v.Low n T (w+10)
  funds : v.Funds T (w+10)
  floor : v.Floor n T
  old : v.p b < n
  other : v.p c < n
  slot : b%4 = 2*k+(1-j)
  large : 2^w*T ≤ v.u c
  larger : v.u c ≤ v.u b
  split : ∃ l : ℤ, c = b+2^(w+9)*(2*l+1)

private theorem same_slot (l : ℤ) (hs : c = b+2^(w+9)*(2*l+1)) :
    c%4 = b%4 := by
  rw [show c = b+4*(2^(w+7)*(2*l+1)) by rw [hs]; ring,Int.add_mul_emod_self_left]

private theorem choose_pair (u : Charge K w) (f : v.Phase j) (g : (v.down (1-j)).Phase k)
    (h : v.Low n T (w+10)) (fund : v.Funds T (w+10))
    (hf : v.Floor n T) (hb : v.p b < n) (hc : v.p c < n)
    (he : b%4 = 2*k+(1-j)) (h₁ : 2^w*T ≤ v.u b) (h₂ : 2^w*T ≤ v.u c)
    (hs : ∃ l : ℤ, c = b+2^(w+9)*(2*l+1)) :
    ∃ B C, v.State w n T j k B C := by
  rcases le_total (v.u c) (v.u b) with h' | h'
  · exact ⟨b,c,u,f,g,h,fund,hf,hb,hc,he,h₂,h',hs⟩
  · obtain ⟨l,hl⟩ := hs
    exact ⟨c,b,u,f,g,h,fund,hf,hc,hb,(same_slot l hl).trans he,h₁,h',-l-1,by rw [hl]; ring⟩

theorem start (u : Charge K w) (f : v.Phase j) (g : (v.down (1-j)).Phase k)
    (h : v.Low n T (w+10)) (fund : v.Funds T (w+10))
    (hf : v.Floor n T) (hh : v.High n (2^w*T) (w+10)) :
    ∃ B C, v.State w n T j k B C := by
  obtain ⟨B,hB,h₁,i,hi⟩ := hh (2*k+(1-j))
  obtain ⟨C,hC,h₂,l,hl⟩ := hh (2*k+(1-j)+2^(w+9))
  apply choose_pair u f g h fund hf hB hC _ h₁ h₂
  · exact ⟨l-i,by rw [hi,hl]; ring⟩
  · rw [show B = 2*k+(1-j)+4*(2^(w+8)*i) by rw [hi]; ring,Int.add_mul_emod_self_left]
    have := f.bit
    have := g.bit
    omega

theorem refill (u : Charge K w) (f : v.Phase j) (g : (v.down (1-j)).Phase k)
    (h : v.Low n T (w+10)) (fund : v.Funds T (w+10))
    (hf : v.Floor n T)
    (hh : ((v.down (1-j)).down k).High n (2^w*T) (w+8)) :
    ∃ B C, v.State w n T j k B C := by
  obtain ⟨x,hx,h₁,i,hi⟩ := hh 0
  obtain ⟨y,hy,h₂,l,hl⟩ := hh (2^(w+7))
  apply choose_pair (b := 2*(2*x+k)+(1-j)) (c := 2*(2*y+k)+(1-j)) u f g h fund hf
    hx hy _ h₁ h₂
  · exact ⟨l-i,by rw [hi,hl]; ring⟩
  · rw [show 2*(2*x+k)+(1-j) = 2*k+(1-j)+4*x by ring,Int.add_mul_emod_self_left]
    have := f.bit
    have := g.bit
    omega

namespace State

theorem big (s : v.State w n T j k b c) : 2^w*T ≤ v.u b := s.large.trans s.larger

theorem ample (s : v.State w n T j k b c) : 1 ≤ T ∧ 4*T ≤ v.u b := by
  obtain ⟨h,h'⟩ := s.charge.ample s.low (by omega)
  exact ⟨h,h'.trans s.big⟩

theorem refund (s : v.State w n T j k b c) :
    (v.down j).Funds (2*v.u b) (w+10) :=
  s.funds.recover j s.charge.scale (s.big.trans (by have := s.ample; omega))

theorem high (s : v.State w n T j k b c) :
    (v.down j).High n (v.u b) (w+9) := by
  have hr := s.charge.reflect s.low s.funds (by omega) s.floor s.phase s.sub s.old s.slot s.big
  have ha := images (k := w+9) s.low s.phase.bit le_rfl hr
  intro r
  obtain ⟨a,ht,hu,he⟩ := ha r
  exact ⟨a,ht,by have := s.ample; omega,he⟩

theorem renew (s : v.State w n T j k b c) :
    (v.down j).Low n (2*v.u b) (w+10) := by
  intro r
  obtain ⟨a,ha,⟨hl,hu⟩,i,hi⟩ := s.low (2*b-(2*r+j))
  obtain ⟨l,hs⟩ := s.split
  have hj := s.phase.bit
  have he : a%2 = j := by
    rw [show a = 2*b-(2*r+j)+2*(2^(w+9)*i) by rw [hi]; ring,
      Int.add_mul_emod_self_left]
    omega
  have hb := s.charge.reflect s.low s.funds (by omega) s.floor s.phase s.sub s.old s.slot s.big
    a ha ⟨hl,hu⟩ he
  have hc := s.charge.reflect s.low s.funds (by omega) s.floor s.phase s.sub s.other
    ((same_slot l hs).trans s.slot) s.large a ha ⟨hl,hu⟩ he
  have h₀ := s.larger
  have hp := v.pos
  have hq := s.large
  have := s.charge.ample s.low (by omega)
  have push (x : ℤ) (hx : v.p (2*x-a) < n) (hm : v.u c ≤ v.u x ∧ v.u x ≤ v.u b)
      (z : ℤ) (hz : 2*(r+2^(w+10)*z)+j = 2*x-a) :
      ∃ y, (v.down j).p y < n ∧
        ((v.down j).V ≤ (v.down j).u y ∧ (v.down j).u y ≤ 2*v.u b) ∧
        ∃ e : ℤ, y = r+2^(w+10)*e := by
    refine ⟨r+2^(w+10)*z,?_,?_,z,rfl⟩
    · change v.p (2*(r+2^(w+10)*z)+j) < n
      rwa [hz]
    · change v.V ≤ v.u (2*(r+2^(w+10)*z)+j) ∧ v.u (2*(r+2^(w+10)*z)+j) ≤ 2*v.u b
      rw [hz,v.third]
      omega
  rcases (show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega) with hi'|hi'
  · exact push b hb ⟨h₀,le_rfl⟩ (-(i/2)) (by rw [hi]; nth_rw 2 [hi']; ring)
  · exact push c hc ⟨le_rfl,h₀⟩ (l-i/2) (by rw [hi,hs]; nth_rw 2 [hi']; ring)

end State
end Erdos195.Inward.View
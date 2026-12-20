import Erdos195.BeaconStock

/-! # Two slow centres replace one lost bit -/

namespace Erdos195.Beacon.Seat

variable {V R T j b c : ℤ} {w n : ℕ} {v : Seat V R}

structure State (v : Seat V R) (w n : ℕ) (T j b c : ℤ) : Prop where
  pos : 1 ≤ V
  ratio : 4 ≤ R
  bit : 0 ≤ j ∧ j < 2
  law : Faces v.p v.u V R j
  low : v.Low n T (w+5)
  floor : v.Floor n T
  old : v.p b < n
  other : v.p c < n
  slow : b%2 ≠ j
  slow' : c%2 ≠ j
  large : R*T ≤ v.u c
  larger : v.u c ≤ v.u b
  split : ∃ l : ℤ, c=b+2^(w+4)*(2*l+1)

theorem choose_pair (hv : 1 ≤ V) (hr : 4 ≤ R) (hi : 0 ≤ j ∧ j < 2)
    (f : Faces v.p v.u V R j) (h : v.Low n T (w+5)) (hf : v.Floor n T)
    (hb : v.p b < n) (hc : v.p c < n) (he : b%2 ≠ j)
    (h₁ : R*T ≤ v.u b) (h₂ : R*T ≤ v.u c) (hs : ∃ l : ℤ, c=b+2^(w+4)*(2*l+1)) :
    ∃ B C, v.State w n T j B C := by
  obtain ⟨l,hl⟩ := hs
  have hz : c%2 ≠ j := by
    rw [show c=b+2*(2^(w+3)*(2*l+1)) by rw [hl]; ring,Int.add_mul_emod_self_left]
    exact he
  rcases le_total (v.u c) (v.u b) with h'|h'
  · exact ⟨b,c,hv,hr,hi,f,h,hf,hb,hc,he,hz,h₂,h',l,hl⟩
  · exact ⟨c,b,hv,hr,hi,f,h,hf,hc,hb,hz,he,h₁,h',-l-1,by rw [hl]; ring⟩

theorem begin_pair (hv : 1 ≤ V) (hr : 4 ≤ R) (h : v.Low n T (w+5))
    (hf : v.Floor n T) (hh : v.High n (R*T) (w+5)) :
    ∃ j b c, v.State w n T j b c := by
  obtain ⟨i,hi,f⟩ := v.base
  obtain ⟨B,hB,h₁,l,hl⟩ := hh (1-i)
  obtain ⟨C,hC,h₂,m,hm⟩ := hh (1-i+2^(w+4))
  refine ⟨i,choose_pair hv hr hi f h hf hB hC ?_ h₁ h₂ ⟨m-l,by rw [hl,hm]; ring⟩⟩
  rw [show B=1-i+2*(2^(w+4)*l) by rw [hl]; ring,Int.add_mul_emod_self_left]
  omega

namespace State
variable (s : v.State w n T j b c)

include s

theorem big : R*T ≤ v.u b := s.large.trans s.larger

theorem bound : 1 ≤ T ∧ 4*T ≤ v.u c :=
  ⟨s.pos.trans (Low.scale s.low),(mul_le_mul_of_nonneg_right s.ratio
    (by have := s.pos.trans (Low.scale s.low); omega)).trans s.large⟩

theorem high : (v.down j).High n (2*v.u b-T) (w+4) :=
  images s.low s.bit le_rfl (returns s.low s.pos s.ratio s.floor s.law s.old s.slow s.big)

theorem renew : (v.down j).Low n (2*v.u b) (w+5) := by
  intro r
  obtain ⟨a,ha,⟨hl,hu⟩,i,hi⟩ := s.low (2*b-(2*r+j))
  obtain ⟨l,hs⟩ := s.split
  have hj := s.bit
  have he : a%2 = j := by
    rw [show a = 2*b-(2*r+j)+2*(2^(w+4)*i) by rw [hi]; ring,
      Int.add_mul_emod_self_left]
    omega
  have hb := returns s.low s.pos s.ratio s.floor s.law s.old s.slow s.big a ha ⟨hl,hu⟩ he
  have hc := returns s.low s.pos s.ratio s.floor s.law s.other s.slow' s.large a ha ⟨hl,hu⟩ he
  have h₀ := s.larger
  have hp := s.pos
  have ht := s.bound
  have push (x : ℤ) (hx : v.p (2*x-a) < n) (hm : v.u c ≤ v.u x ∧ v.u x ≤ v.u b)
      (z : ℤ) (hz : 2*(r+2^(w+5)*z)+j = 2*x-a) :
      ∃ y, (v.down j).p y < n ∧
        (V ≤ (v.down j).u y ∧ (v.down j).u y ≤ 2*v.u b) ∧
        ∃ e : ℤ, y = r+2^(w+5)*e := by
    refine ⟨r+2^(w+5)*z,?_,?_,z,rfl⟩
    · change v.p (2*(r+2^(w+5)*z)+j) < n
      rwa [hz]
    · change V ≤ v.u (2*(r+2^(w+5)*z)+j) ∧ v.u (2*(r+2^(w+5)*z)+j) ≤ 2*v.u b
      rw [hz,v.third]
      omega
  rcases (show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega) with hi'|hi'
  · exact push b hb ⟨h₀,le_rfl⟩ (-(i/2)) (by rw [hi]; nth_rw 2 [hi']; ring)
  · exact push c hc ⟨le_rfl,h₀⟩ (l-i/2) (by rw [hi,hs]; nth_rw 2 [hi']; ring)

end State
end Erdos195.Beacon.Seat

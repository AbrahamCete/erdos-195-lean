import Erdos195.BeaconRenew

/-!
# Unbounded amplification in a single finite history

Every transition preserves the cut in time. Two extra amplifications
pay for replacing the height by twice the larger centre.
-/

namespace Erdos195.Beacon.Seat

variable {V R T j b c : ℤ} {w n : ℕ} {v : Seat V R}

private theorem resupply {i k : ℤ} (hv : 1 ≤ V) (hr : 4 ≤ R)
    (hi : 0 ≤ i ∧ i < 2) (f : Faces v.p v.u V R i)
    (h : v.Low n T (w+5)) (hf : v.Floor n T)
    (hh : ((v.down (1-i)).down k).High n (R*T) (w+3)) :
    ∃ B C, v.State w n T i B C := by
  obtain ⟨x,hx,h₁,l,hl⟩ := hh 0
  obtain ⟨y,hy,h₂,m,hm⟩ := hh (2^(w+2))
  apply choose_pair (b := 2*(2*x+k)+(1-i)) (c := 2*(2*y+k)+(1-i))
    hv hr hi f h hf hx hy (by omega) h₁ h₂
  exact ⟨m-l,by rw [hl,hm]; ring⟩

private theorem scale (h : 4 ≤ R) (he : R ≤ (2:ℤ)^w)
    (ht : 1 ≤ T) (hb : 4*T ≤ b) :
    R*(2*b) ≤ 2^(w+2)*(2*b-T-T)+T := by
  have hw : 4*R ≤ (2:ℤ)^(w+2) := by rw [pow_add]; norm_num; linarith
  have := mul_le_mul_of_nonneg_right hw (show 0 ≤ 2*b-T-T by omega)
  have := mul_nonneg (show 0 ≤ R by omega) (show 0 ≤ 6*b-8*T by omega)
  linarith

theorem State.next (s : v.State w n T j b c) (he : R ≤ (2:ℤ)^w) :
    ∃ i B C, (v.down j).State w n (2*v.u b) i B C := by
  let W := v.down j
  obtain ⟨i,hi,f⟩ := W.base
  let Z := W.down (1-i)
  obtain ⟨k,hk,g⟩ := Z.base
  let Y := Z.down (1-k)
  have h₀ : W.Low n T (w+4) := Net.down s.low j
  have h₁ : Z.Low n T (w+3) := Net.down h₀ (1-i)
  have h₂ : Y.Low n T (w+2) := Net.down h₁ (1-k)
  have high : Y.High n (2*v.u b-T) (w+2) :=
    Net.down (Net.down s.high (1-i)) (1-k)
  have floor := s.floor.down j
  have hb := s.bound
  have hm := s.larger
  have hu := s.big
  obtain ⟨x,hx,hx'⟩ := multiply s.pos s.ratio h₂ high
    ((floor.down (1-i)).down (1-k)) (by omega)
  let y := 2*x+(1-k)
  have hy : Z.p y < n := hx
  have ht : R*(2*v.u b) ≤ Z.u y := (scale s.ratio he hb.1 (by omega)).trans hx'
  have hf : W.Floor n (2*v.u b) := floor.weaken (by omega)
  have new : Z.Low n (2*v.u b) (w+4) := Net.down s.renew (1-i)
  have hr := returns new s.pos s.ratio (hf.down (1-i)) g hy (by unfold y; omega) ht
  have fill := images new hk ht hr
  have hc := mul_le_mul_of_nonneg_right s.ratio (show 0 ≤ 2*v.u b by omega)
  exact ⟨i,resupply (k := k) s.pos s.ratio hi f s.renew hf (High.lower fill (by omega))⟩

private theorem State.extend (s : v.State w n T j b c) (he : R ≤ (2:ℤ)^w) (m : ℕ) :
    ∃ x, v.p x < n ∧ T+m ≤ v.u x := by
  induction m generalizing v T j b c with
  | zero =>
    have := s.bound
    have := s.larger
    exact ⟨b,s.old,by omega⟩
  | succ m ih =>
    obtain ⟨i,B,C,t⟩ := s.next he
    obtain ⟨x,hx,hx'⟩ := ih t
    change 2*v.u b+m ≤ v.u (2*x+j) at hx'
    have := s.bound
    have := s.larger
    exact ⟨2*x+j,hx,by omega⟩

theorem blocked (hv : 1 ≤ V) (hr : 4 ≤ R) (he : R ≤ (2:ℤ)^w)
    (h : v.Low n T (w+5)) (hf : v.Floor n T) (hh : v.High n (R*T) (w+5)) : False := by
  obtain ⟨_,_,_,s⟩ := begin_pair hv hr h hf hh
  obtain ⟨M,hm⟩ := v.fence n
  obtain ⟨x,hx,hu⟩ := s.extend he (M-T+1).toNat
  have := hm x hx
  omega

end Erdos195.Beacon.Seat

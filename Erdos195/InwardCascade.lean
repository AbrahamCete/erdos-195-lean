import Erdos195.InwardState

/-!
# Reproducing a state inside a single cut

A first high net in the fast child loses a bit of resolution.
Three more projections and w+2 amplifications at the original
threshold provide a point high enough to pay for a transfer at the
renewed threshold. This gives another pair of well-separated centres.
-/

namespace Erdos195.Inward.View

variable {K w n : ℕ} {v : View K} {T j k b c : ℤ}

private theorem replenish (s : v.State w n T j k b c) :
    ∃ i l B C, (v.down j).State w n (2*v.u b) i l B C := by
  let W := v.down j
  obtain ⟨i,hi⟩ := W.settled
  let Z := W.down (1-i)
  obtain ⟨l,hl⟩ := Z.settled
  obtain ⟨p,hp⟩ := (Z.down (1-l)).settled
  let Y := (Z.down (1-l)).down p
  have hlo : Y.Low n T (w+6) := ((((s.low.child j).child (1-i)).child (1-l)).child p)
  have funds : Y.Funds T (w+6) := ((((s.funds.child j).child (1-i)).child (1-l)).child p)
  have hhi : Y.High n (v.u b) (w+6) := (((Net.down s.high (1-i)).down (1-l)).down p)
  have hf : Z.Floor n T := (s.floor.down j).down (1-i)
  obtain ⟨x,hx,hu⟩ := s.charge.compound (w+2) (Net.weaken hlo (by omega))
    (funds.weaken (by omega)) (Net.weaken hhi (by omega)) ((hf.down _).down _) s.big
  let z := 2*(2*x+p)+(1-l)
  change Z.p z < n at hx
  change T+2^(w+2)*(v.u b-T) ≤ Z.u z at hu
  have ht := s.ample
  have hn : 2^w*(2*v.u b) ≤ Z.u z := by
    have hc := mul_le_mul_of_nonneg_left (show 2*v.u b ≤ 4*(v.u b-T) by omega)
      (by positivity : 0 ≤ (2:ℤ)^w)
    rw [show (2:ℤ)^w*(4*(v.u b-T)) = 2^(w+2)*(v.u b-T) by ring] at hc
    omega
  have H := s.renew.child (1-i)
  have hz : z%4 = 2*p+(1-l) := by
    rw [show z = 2*p+(1-l)+4*x by unfold z; ring,Int.add_mul_emod_self_left]
    have := hp.bit
    have := hl.bit
    omega
  have hj := s.charge.reflect H (s.refund.child (1-i)) (by omega) (hf.weaken (by omega)) hl hp hx hz hn
  have hq := images (k := w+8) H hl.bit hn hj
  have hmid : (Z.down l).High n (2^w*(2*v.u b)) (w+8) := by
    intro r
    obtain ⟨a,ha,hm,he⟩ := hq r
    change 2*(2^w*(2*v.u b))-2*v.u b ≤ (Z.down l).u a at hm
    have := s.charge.ample H (by omega)
    exact ⟨a,ha,by omega,he⟩
  exact ⟨i,l,refill s.charge hi hl s.renew s.refund ((s.floor.down j).weaken (by omega)) hmid⟩

private theorem overflow (s : v.State w n T j k b c) (m : ℕ) :
    ∃ x, v.p x < n ∧ T+m ≤ v.u x := by
  induction m generalizing v T j k b c with
  | zero =>
    have := s.ample
    exact ⟨b,s.old,by omega⟩
  | succ m ih =>
    obtain ⟨i,l,B,C,h⟩ := replenish s
    obtain ⟨x,hx,he⟩ := ih h
    change 2*v.u b+m ≤ v.u (2*x+j) at he
    have := s.ample
    exact ⟨2*x+j,hx,by omega⟩

theorem Charge.bounded (u : Charge K w) (h : v.Low n T (w+10))
    (fund : v.Funds T (w+10)) (hf : v.Floor n T)
    (hh : v.High n (2^w*T) (w+10)) : False := by
  obtain ⟨j,hj⟩ := v.settled
  obtain ⟨k,hk⟩ := (v.down (1-j)).settled
  obtain ⟨b,c,s⟩ := start u hj hk h fund hf hh
  obtain ⟨U,hu⟩ := v.fence n
  obtain ⟨x,hx,he⟩ := overflow s U.natAbs
  have := hu _ hx
  have := s.ample
  omega

end Erdos195.Inward.View
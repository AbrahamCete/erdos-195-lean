import Erdos195.ApertureTransfer

/-! # Repeated amplification using the fast half of the slow child -/

namespace Erdos195.Inward.View

variable {K n w m : ℕ} {v : View K} {T j k H b : ℤ}

theorem Net.pick_slot {Q : ℤ → Prop} (h : v.Net n Q m) (hm : 2 ≤ m)
    (hj : 0 ≤ j ∧ j < 2) (hk : 0 ≤ k ∧ k < 2) :
    ∃ b, v.p b < n ∧ Q (v.u b) ∧ b%4 = 2*k+(1-j) := by
  obtain ⟨b,hb,hu,i,hi⟩ := h.weaken hm (2*k+(1-j))
  norm_num at hi
  exact ⟨b,hb,hu,by rw [hi,Int.add_mul_emod_self_left]; omega⟩

namespace Charge

theorem ample (u : Charge K w) (h : v.Low n T m) (hm : 1 ≤ m) :
    1 ≤ T ∧ 4*T ≤ 2^w*T := by
  have hh := Low.scale h hm
  have hp := v.pos
  exact ⟨by omega,mul_le_mul_of_nonneg_right u.large (by omega)⟩

theorem reflect (u : Charge K w) (h : v.Low n T m) (fund : v.Funds T m)
    (hm : 3 ≤ m)
    (hf : v.Floor n T) (hj : v.Phase j) (hk : (v.down (1-j)).Phase k)
    (hb : v.p b < n) (he : b%4 = 2*k+(1-j)) (hu : 2^w*T ≤ v.u b) :
    v.Returns n T j b := u.pay (Net.weaken h hm) (fund.weaken hm) hf hj hk hb he hu

theorem compound (u : Charge K w) (s : ℕ) (h : v.Low n T (s+3))
    (fund : v.Funds T (s+3)) (hh : v.High n H (s+3)) (hf : v.Floor n T) (hu : 2^w*T ≤ H) :
    ∃ b, v.p b < n ∧ T + 2^s*(H-T) ≤ v.u b := by
  induction s generalizing v H with
  | zero =>
    obtain ⟨b,hb,hm,_⟩ := hh 0
    exact ⟨b,hb,by norm_num; omega⟩
  | succ s ih =>
    have h' : v.Low n T (s+3+1) := h
    obtain ⟨j,hj⟩ := v.settled
    obtain ⟨k,hk⟩ := (v.down (1-j)).settled
    obtain ⟨c,hc,hm,he⟩ := Net.pick_slot hh (by omega) hj.bit hk.bit
    have hr := u.reflect h' fund (by omega) hf hj hk hc he (hu.trans hm)
    have hh' := images h' hj.bit hm hr
    have ht := u.ample h' (by omega)
    obtain ⟨b,hb,hb'⟩ := ih (Low.child h' j) (fund.child j) hh' (hf.down _) (by omega)
    refine ⟨2*b+j,hb,?_⟩
    rw [show T+2^(s+1)*(H-T) = T+2^s*(2*H-T-T) by ring]
    exact hb'

end Charge
end Erdos195.Inward.View

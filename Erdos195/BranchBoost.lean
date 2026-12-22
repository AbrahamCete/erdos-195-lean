import Erdos195.BranchProject

/-! # The bounded part of the amplification -/

namespace Erdos195.Branch.Grid
open Beacon

variable {M : Budget} {j l b H T : ℤ} {k d m n : ℕ} {v : Grid M k}

theorem band (h : Bank v n T (d+1)) (lv : v.Live 2) (hd : 2 ≤ d) (hf : fee M (k+2) ≤ T)
    (hj : Phase v.q j) (hl : Phase (v.down (1-j)).q l)
    (hb : High v n H b) (hH : 128*T ≤ H) (hbp : b%4 = 1-j+2*l) :
    Cover (Band (v.down j) n H (2*v.u b)) d := by
  apply ((h.down j).low.shift (b-j)).mono
  intro x hx
  have ha := Low.down.mp hx
  have := hj.bit
  apply Band.down.mpr
  rw [show 2*x+j=2*b-(2*(b-j-x)+j) by ring]
  refine ⟨(pay (h.trim (by omega)) lv hf hj hl ha (by omega) (hH.trans hb.2) hbp).trans hb.1,?_⟩
  rw [v.echo]
  have := ha.2
  have := hb.2
  constructor <;> omega

/-- Each ordinary doubling spends one bit of both nets. -/
theorem boost (h : Bank v n T d) (hs : Cover (High v n H) d)
    (lv : v.Live (m+2)) (hd : m+2 ≤ d) (hf : fee M (k+m+2) ≤ T) (hg : 128*T ≤ H) :
    ∃ b, High v n (T+2^m*(H-T)) b := by
  induction m generalizing k H d with
  | zero =>
    obtain ⟨x,hx⟩ := hs 0
    rw [pow_zero,one_mul,add_sub_cancel]
    exact ⟨_,hx⟩
  | succ m ih =>
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    obtain ⟨j,hj⟩ := lv.phase
    obtain ⟨l,hl⟩ := (lv.down (1-j)).phase
    obtain ⟨x,hx⟩ := hs.weaken (show 2 ≤ e+1 by omega) (1-j+2*l)
    have := hj.bit
    have := hl.bit
    have hf' := (fee_mono v.pos.le (show k+2 ≤ k+m.succ+2 by omega)).trans hf
    have hc := double h (lv.trim (by omega)) (by omega) hf' hj hl hx hg (by norm_num;omega)
    have he := v.enough
    have := step (k := k)
    have := (fee_mono v.pos.le (show k ≤ k+2 by omega)).trans hf'
    obtain ⟨b,hb⟩ := ih (h.down j) hc (lv.down j) (by omega) (by rwa [show k+1+m+2=k+m.succ+2 by omega])
      (by omega)
    rw [show T+2^m*(2*H-T-T)=T+2^m.succ*(H-T) by rw [pow_succ];ring] at hb
    exact ⟨_,High.down.mp hb⟩

/-- The cheapest pivot in one slot can be used as the new threshold
for the whole net in that slot, not just for the chosen point. -/
theorem bottom (h : Cover (High v n H) d) :
    ∃ b, High v n H b ∧ Cover (High v n (v.u b)) d := by
  obtain ⟨z,hz⟩ := h 0
  obtain ⟨B,⟨b,hb,rfl⟩,hm⟩ := Int.exists_least_of_bdd
    (P := fun B => ∃ a, High v n H a ∧ v.u a=B)
    ⟨H,by rintro _ ⟨a,ha,rfl⟩;exact ha.2⟩ ⟨_,_,hz,rfl⟩
  exact ⟨b,hb,h.mono fun a ha => ⟨ha.1,hm _ ⟨a,ha,rfl⟩⟩⟩

end Erdos195.Branch.Grid

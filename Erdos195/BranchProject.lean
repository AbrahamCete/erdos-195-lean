import Erdos195.BranchStock

/-!
# Projecting a whole return across a fork

The original low net supplies the lower bits of an output. The
return supplies the remaining bits, even when both sets use arbitrary
lifts of every residue. No comparison across different cuts is made.
-/

namespace Erdos195.Branch.Grid
open Beacon

variable {M : Budget} {L H T Y j l r : ℤ} {k d e n t : ℕ} {v : Grid M k}

private theorem project {P Q : Pile} (h : Bank v n T d) (hj : Phase v.q j)
    (ht : 1 ≤ t) (hd : t+2 ≤ d) (hr : r%2=l)
    (hs : Cover (slice P t r) e)
    (move : ∀ a b z, Low v n T a → a%2=j → P b → (2*b+(1-j))%4=1-j+2*l →
      2*z+j = 2*(2*b+(1-j))-a → Q z) :
    Cover Q (t+1+e) := by
  intro u
  let m := 2*r+(1-j)-u
  obtain ⟨x,hx⟩ := h.low.weaken hd (2*m-j)
  obtain ⟨y,hy⟩ := hs x
  have := hj.bit
  have hf : (2*m-j+2^(t+2)*x)%2=j := by
    rw [pow_succ' _ (t+1),mul_assoc];omega
  have hb : (2*(r+2^t*(x+2^e*y))+(1-j))%4=1-j+2*l := by
    obtain ⟨b,hb⟩ := (show (2:ℤ) ∣ 2^t from pow_dvd_pow _ ht)
    rw [hb,mul_assoc]
    omega
  refine ⟨y,move _ _ _ hx hf hy hb ?_⟩
  unfold m
  rw [pow_add _ (t+1) e,pow_add _ t 2,pow_succ]
  ring

/-- A return of depth e after t levels becomes a state of depth
t+1+e. Its new low representatives reach the old high threshold. -/
theorem fork (s : Stock v n L H d) (lv : v.Live 2) (hp : 128*fee M (k+2) ≤ H) (hj : Phase v.q j)
    (hl : Phase (v.down (1-j)).q l)
    (w : Return (v.down (1-j)) n l H Y t e) (ht : 1 ≤ t) (hd : t+2 ≤ d) :
    ∃ Z ≥ Y, Stock (v.down j) n H Z (t+1+e) := by
  obtain ⟨T,ht',hg,hf,h,_⟩ := s.spend hp
  obtain ⟨r,U,hr,hU,hY,hs,hh⟩ := w
  have hx := h.trim (show 3 ≤ d by omega)
  refine ⟨2*Y-T,by omega,2*U,by omega,by omega,by omega,
    (h.more (by omega : T ≤ 2*U)).floor.down _,?_,?_⟩
  · apply project h hj ht hd hr hs
    intro a b z ha he hb hc hz
    have hu := Band.down.mp hb
    have hi := pay hx lv hf hj hl ha he (hg.trans hu.2.1) hc
    apply Band.down.mpr
    rw [hz]
    refine ⟨hi.trans hu.1,?_⟩
    rw [v.echo]
    have := ha.2
    have := hu.2
    constructor <;> omega
  · apply project h hj ht hd hr hh
    intro a b z ha he hb hc hz
    have hu := High.down.mp hb
    have := hu.2
    have hi := pay hx lv hf hj hl ha he (by omega) hc
    apply High.down.mpr
    rw [hz]
    refine ⟨hi.trans hu.1,?_⟩
    rw [v.echo]
    have := ha.2
    omega

end Erdos195.Branch.Grid

import Erdos195.TideReach
import Erdos195.TideRow

/-!
# The branch payment lemma for dyadic turns

When the credit at a node is zero, the two moved points remain in
opposite phases. One of them would have to be earlier than an old
point of the other phase. Positive credit pays for any other split.
-/

namespace Erdos195.Tide
open Chord Beacon

def Safe (w : Board) := Function.Injective w.p ∧ w.Sealed

noncomputable def charge (w : Board) (m : ℕ) :=
  3*w.total (m+3) - w.credit (m+3)

theorem balance (w : Board) (m : ℕ) :
    charge (w.down 0) m + charge (w.down 1) m ≤ charge w (m+1) ∧
    (0 < w.credit (m+1+3) →
      charge (w.down 0) m + charge (w.down 1) m < charge w (m+1)) := by
  have := (w.down 0).cap (m+3)
  have := (w.down 1).cap (m+3)
  unfold charge
  rw [show m+1+3=m+3+1 by omega,Board.credit.eq_2 w (m+3),Board.total_step w (m+3)]
  omega

variable {w : Board} {a S T : ℕ}

theorem single (he : (S:ℤ)%2 = 0) (fit : Fit w a S) (h : Cross w 256 2 (2*S)) (f : Flat w.p w.lo w.hi 2) :
    ¬ Both w a S T := by
  obtain ⟨hl,hu⟩ := fit
  have slow (u v : ℤ) (hu₀ : a ≤ u) (hu₁ : u < (a:ℤ)+S)
      (hv₀ : a ≤ v) (hv₁ : v < (a:ℤ)+S) (ho : (v-u)%2 = 1)
      (lu : Lost w.p T S u) (lv : Lost w.p T S v) : ¬ Fast w.p 1 (u+S) := by
    intro ht
    have hh := h (u+S) v (by omega) (by rw [abs_le]; omega) (by omega)
      (by omega) (clip f (by omega) (by omega)) ht
    exact (not_lt.mpr lu.2) (hh.trans lv.1)
  rintro ⟨x,y,hx,hx',hy,hy',e,lx,ly⟩
  have hx₀ := slow x y hx hx' hy hy' e lx ly
  have hy₀ := slow y x hy hy' hx hx' (by omega) ly lx
  exact hy₀ ((f.toggle (by decide : (0:ℤ)<1) one (by decide)
    (x := x+S) (y := y+S) (z := y-x) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
    (by ring) e).mpr hx₀)

theorem dyadicRule : Rule Safe charge where
  down w hw r _ _ := ⟨child_inj hw.1 r, hw.2.down r⟩
  sum w m := (balance w m).1
  pay w m n a T hs hw fit both := by
    apply (balance w n).2
    by_contra! h
    have he : w.credit (n+1+3) = 0 := by omega
    have f := Board.flat (n := n+1+1) he
    have hr : Cross w 256 2 (2*↑(2^(m+1):ℕ)) := by
      apply reach (n := n+1) hw.1 hw.2 (by norm_cast; exact Nat.succ_le_of_lt (by positivity)) (by decide) _ (by omega)
      have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hs
      push_cast
      rw [pow_succ' _ (m+1)] at this
      omega
    refine single ?_ fit hr f both
    rw [pow_succ',Nat.cast_mul,Nat.cast_ofNat]; omega

end Erdos195.Tide

import Erdos195.BranchSignal

/-! # The two fourth-term tests on a priced grid -/

namespace Erdos195.Branch.Grid
open Beacon Flare

variable {M : Budget} {T j l i a b x y : ℤ} {k : ℕ} {v : Grid M k}

theorem flip_down (v : Grid M k) (i : ℤ) : v.flip.down (-i) = (v.down i).flip := by
  simp only [down,flip,u,mul_neg,neg_add,add_comm]

theorem Signal.outgoing (h : Signal (v.down i) T l) (hl : 0 ≤ l ∧ l < 2)
    (hx : T ≤ v.u x)
    (he : x%4=(i+2*l)%4) : v.q x < v.q (x+2) := by
  let z := (x-i)/2
  have hz : 2*z+i=x := by unfold z;omega
  have h₁ := (h z (by rw [down_u,hz];exact hx)).mpr (by unfold z;omega)
  unfold Rise at h₁
  rwa [down_q,down_q,hz,show 2*(z+1)+i=x+2 by omega] at h₁

theorem Signal.incoming (h : Signal (v.down i) T l) (hl : 0 ≤ l ∧ l < 2)
    (hx : T ≤ v.u (x-2))
    (he : x%4=(i+2*(1-l))%4) : v.q (x-2) < v.q x := by
  have := h.outgoing hl hx (by omega)
  rwa [sub_add_cancel] at this

private theorem compare (lv : v.Live 0) (hc : fee M k ≤ T) (hs : Signal v T j)
    (hxy : x < y) (hu : v.u y ≤ 3*v.u x)
    (hx : T ≤ v.u x) (he : x%2 = j) (hn : y%2 ≠ j)
    (e : v.q x < v.q (x+2) ∨ v.q (y-2) < v.q y) :
    v.q x < v.q y := by
  obtain ⟨D,_,hs',w⟩ := v.room lv (hc.trans hx)
  have hg : y-x ≤ D := by
    apply Int.le_of_mul_le_mul_left _ (by positivity : (0:ℤ) < 2^k)
    rw [v.diff]
    have := v.strict hxy
    omega
  rcases e with e|e
  · have hh := (hs (y-1) (hx.trans (v.mono (by omega)))).mpr (by omega)
    rw [Rise,sub_add_cancel] at hh
    exact w.leave (by omega) hxy hg (by omega) (by decide : (0:ℤ)<2)
      (by decide) (by omega) e hh
  · exact w.arrive (by omega) hxy hg (by omega) (by decide : (0:ℤ)<2)
      (by decide) (by omega) ((hs _ hx).mpr he) e

/-- If the fast third term can leave at mesh two, or the slow
fourth term can be entered there, the third must precede the second. -/
theorem reflect (lv : v.Live 0) (hc : fee M k ≤ T) (hs : Signal v T j)
    (ha : a%2=j) (hb : b%2 ≠ j) (he : v.q a < v.q b)
    (hl : T ≤ v.u (2*b-a)) (h₁ : v.u a < v.u b)
    (h₂ : v.u (3*b-2*a) ≤ 3*v.u (2*b-a))
    (e : v.q (2*b-a) < v.q (2*b-a+2) ∨ v.q (3*b-2*a-2) < v.q (3*b-2*a)) :
    v.q (2*b-a) < v.q b := by
  have hxy := v.strict.lt_iff_lt.mp h₁
  have hne := v.inj.ne (show 2*b-a ≠ b by omega)
  exact (lt_or_gt_of_ne hne).resolve_right fun h =>
    v.free a b he h (compare lv hc hs (by omega) h₂ hl (by omega) (by omega) e)

end Erdos195.Branch.Grid

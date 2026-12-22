import Erdos195.BranchBoost

/-!
# A return with no recursive calls

Only one normalized position, the minimum in a helper class, has
to be chosen before the ten ordinary doublings.
-/

namespace Erdos195.Branch.Grid
open Beacon

variable {M : Budget} {j L H : ℤ} {k d n : ℕ} {v : Grid M k}

private theorem short (s : Stock v n L H (d+1)) (hd : 13 ≤ d) (hj : Phase v.q j)
    (lv : v.Live 14) (hp : 128*fee M (k+14) ≤ H) : ∃ Y ≥ 2*H, Return v n j H Y 1 d := by
  obtain ⟨l,hl⟩ := (lv.down (1-j)).phase
  obtain ⟨T,ht,hg,hf,h,hs⟩ := s.spend hp
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  let w := (v.down (1-j)).down l
  have move (x : ℤ) : w.u x = v.u (2*(2*x+l)+(1-j)) := by unfold w;rw [down_u,down_u]
  have slot (x : ℤ) : (2*(2*x+l)+(1-j))%4=1-j+2*l := by
    have := hj.bit;have := hl.bit;omega
  have low : Bank w n T e := (h.down (1-j)).down l
  obtain ⟨b,hb,hb'⟩ := bottom (high_down (high_down hs (1-j)) l)
  have he : H ≤ w.u b := hb.2
  obtain ⟨y,hy⟩ := boost low hb' (m := 10) ((lv.down _).down _) (by omega) hf (hg.trans he)
  let Y := T+2^10*(w.u b-T)
  have hy' : 512*w.u b ≤ Y := by unfold Y;norm_num;omega
  have hc := (fee_mono v.pos.le (show k+2 ≤ k+14 by omega)).trans hf
  have h₁ := band h (lv.trim (by decide)) (by omega) hc hj hl (High.down.mp (High.down.mp hb)) hg (slot b)
  rw [←move] at h₁
  have h₂ := double h (lv.trim (by decide)) (by omega) hc hj hl (High.down.mp (High.down.mp hy))
    (show 128*T ≤ Y by omega) (slot y)
  exact ⟨Y,by omega,returned hj.bit (by omega) (by omega) h₁
    (h₂.mono fun _ hx => ⟨hx.1,by have : 2*Y-T ≤ _ := hx.2;omega⟩)⟩

theorem next (s : Stock v n L H d) (hd : 15 ≤ d) (hj : Phase v.q j)
    (lv : v.Live 15) (hp : 128*fee M (k+15) ≤ H) :
    ∃ Z ≥ 2*H, Stock (v.down j) n H Z d := by
  obtain ⟨l,hl⟩ := (lv.down (1-j)).phase
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
  obtain ⟨Y,hY,w⟩ := short (s.down (1-j)) (by omega) hl (lv.down _) hp
  have := fee_mono v.pos.le (show k+2 ≤ k+15 by omega)
  obtain ⟨Z,hZ,hz⟩ := fork s (lv.trim (by decide)) (by omega) hj hl w (by decide) (by omega)
  exact ⟨Z,hY.trans hZ,hz.trim (by omega)⟩

/-- Two steps suffice. Length at least two is important: it gives
the right child two extra bits after the left subtree returns. -/
theorem leaf (s : Stock v n L H d) (hd : 15 ≤ d) (hj : Phase v.q j)
    (lv : v.Live 16) (hp : 128*fee M (k+16) ≤ H) :
    ∃ Y ≥ 2*H, Return v n j H Y 2 d := by
  have := fee_mono v.pos.le (show k+15 ≤ k+16 by omega)
  have := s.pos
  obtain ⟨Z,hZ,hz⟩ := next s hd hj (lv.trim (by decide)) (by omega)
  obtain ⟨l,hl⟩ := (lv.down j).phase
  obtain ⟨Y,hY,hy⟩ := next hz hd hl (lv.down j) (show 128*fee M (k+16) ≤ Z by omega)
  exact ⟨Y,by omega,(hy.send hl.bit).up hj.bit (by omega)⟩

end Erdos195.Branch.Grid

import Erdos195.TideBoard

/-!
# A comparison on a clean subinterval, with locally budgeted descendants

The price scale doubles and the acceleration parameter squares in a
child. This permits doubly exponential reach in the number of layers.
-/

namespace Erdos195.Tide
open Chord Beacon

variable {w : Board} {b v G c L U : ℤ}

def Cross (w : Board) (b v G : ℤ) := ∀ x y, (y-x)%2 = 1 → |y-x| ≤ G →
  w.lo ≤ x-b*(b*v)*G → x+b*(b*v)*G ≤ w.hi →
  Flat w.p (x-b*(b*v)*G) (x+b*(b*v)*G) 2 → Fast w.p 1 x → w.p x < w.p y

def Below (w : Board) (b v G : ℤ) := ∀ z, 1 ≤ z → b*v*z ≤ G →
  ∀ r, 0 ≤ r → r < 2 → Cross (w.down r) (2*b) (v*v) z

private theorem pull_flat (hc : Clean w.p L U) (x H : ℤ)
    (hl : L ≤ x-2*H) (hu : x+2*H ≤ U) :
    Flat (w.down (x%2)).p (x/2-H) (x/2+H) 2 := by
  intro y d hy hd hdy he
  have hh : Band (-H) H (y-x/2) := by
    rcases hy with ⟨_,_⟩
    exact ⟨by omega,by omega⟩
  have h := hc.child_range x H hl hu _ d hh hd hdy he
  simp only [Board.down,Fast,child] at h ⊢
  rw [show 2*(y-x/2)+x=2*y+x%2 by omega,
      show 2*(y-x/2+d)+x=2*(y+d)+x%2 by omega,
      show 2*(y-x/2+d+d)+x=2*(y+d+d)+x%2 by omega] at h
  exact h

private theorem child_link {Q : ℤ} (h : Below w b v G)
    (hb : 64 ≤ (b*v)) (hq : 1 ≤ Q) (he : (b*v)*Q ≤ G)
    (hl : w.lo ≤ c-23*(b*v)*G) (hu : c+23*(b*v)*G ≤ w.hi)
    (hc : Clean w.p (c-23*(b*v)*G) (c+23*(b*v)*G)) :
    Across w.p (c-13*(b*v)*G) (c+13*(b*v)*G) 2 Q := by
  intro x y z hx _ e hz ht hf
  let H := 2*b*(2*b*(v*v))*Q
  have hlim : 2*H ≤ 8*(b*v)*G := by
    have := mul_le_mul_of_nonneg_left he (by omega : 0 ≤ (b*v))
    unfold H; linarith
  have hpos := mul_nonneg (by omega : 0 ≤ (b*v))
    ((mul_nonneg (by omega) (by omega : 0 ≤ Q)).trans he)
  have xl : c-23*(b*v)*G ≤ x-2*H := by have := hx.1; linarith
  have xu : x+2*H ≤ c+23*(b*v)*G := by have := hx.2; linarith
  have f := pull_flat hc x H xl xu
  have h' := h _ hq he (x%2) (by omega) (by omega)
  have eq : 2*(x/2+z)+x%2 = y := by omega
  have ff : Fast (w.down (x%2)).p 1 (x/2) := by
    unfold Board.down Fast child
    simp only [show 2*(x/2)+x%2=x by omega,show 2*(x/2+1)+x%2=x+2 by omega]
    exact hf
  have t := h' (x/2) (x/2+z) (by omega) (by simpa using ht)
    (by change (w.lo+1-x%2)/2 ≤ x/2-H; omega)
    (by change x/2+H ≤ (w.hi-x%2)/2; omega) f ff
  simp only [Board.down,child,show 2*(x/2)+x%2=x by omega,eq] at t
  exact t

private theorem child_gap (hp : Function.Injective w.p) (h : Below w b v G)
    (hg : 1 ≤ G) (hb : 64 ≤ (b*v))
    (hl : w.lo ≤ c-23*(b*v)*G) (hu : c+23*(b*v)*G ≤ w.hi)
    (hc : Clean w.p (c-23*(b*v)*G) (c+23*(b*v)*G)) :
    ∃ Q : ℤ, 1 ≤ Q ∧ G ≤ 2*(b*v)*Q ∧ Across w.p (c-13*(b*v)*G) (c+13*(b*v)*G) 2 Q := by
  by_cases ht : G ≤ (b*v)
  · have hbg := mul_pos (by omega : 0 < (b*v)) (by omega : 0 < G)
    have f := clip hc.1 (a := c-13*(b*v)*G) (z := c+13*(b*v)*G) (by linarith) (by linarith)
    exact ⟨1,le_rfl,by linarith,f.unit hp (by decide) two le_rfl⟩
  let Q := G/(b*v)
  have hq : 1 ≤ Q := (Int.le_ediv_iff_mul_le (by omega : 0 < (b*v))).mpr (by omega)
  have he : (b*v)*Q ≤ G := by rw [mul_comm]; exact Int.ediv_mul_le _ (by omega)
  have hr : G < (Q+1)*(b*v) := (Int.ediv_lt_iff_lt_mul
    (by omega : 0 < (b*v))).mp (by unfold Q; omega)
  exact ⟨Q,hq,by nlinarith,child_link h hb hq he hl hu hc⟩

theorem gate (hp : Function.Injective w.p) (h4 : w.Sealed) (h : Below w b v G)
    (hg : 1 ≤ G) (hb : 64 ≤ (b*v))
    (hl : w.lo ≤ c-23*(b*v)*G) (hu : c+23*(b*v)*G ≤ w.hi)
    (hc : Clean w.p (c-23*(b*v)*G) (c+23*(b*v)*G)) :
    Across w.p (c-4*G) (c+4*G) 1 G := by
  obtain ⟨Q,hq,he,ch⟩ := child_gap hp h hg hb hl hu hc
  have hbg := mul_le_mul_of_nonneg_right hb (by omega : 0 ≤ G)
  have f := clip hc.1 (a := c-13*(b*v)*G) (z := c+13*(b*v)*G) (by linarith) (by linarith)
  let n := (4*(b*v)).toNat
  have hn : (n:ℤ) = 4*(b*v) := Int.toNat_of_nonneg (by omega)
  have core (x : ℤ) (hx : Band (c-4*G) (c+4*G) x) :
      Core (c-13*(b*v)*G) (c+13*(b*v)*G) (3*1*G*n) x := by
    obtain ⟨_,_⟩ := hx
    rw [hn]
    exact ⟨by linarith,by linarith⟩
  intro x y z hx hy e hz ht hf
  apply sweep f hp (h4.guard (by linarith) (by linarith)) (by decide : (0:ℤ)<1) one le_rfl hg hq
    ch n x y z (core _ hx) (core _ hy) e hz ht _ hf
  rw [hn]
  linarith

end Erdos195.Tide

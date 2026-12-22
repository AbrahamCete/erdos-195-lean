import Erdos195.SailRun
import Erdos195.TideReach

/-!
# An interior comparison from one clear child

No step-four information about the opposite parity is needed. The
child need only be clean in this local interval, not on its whole board.
-/

namespace Erdos195.Sail
open Chord Tide Beacon

variable {w : Board} {c r b v G x H : ℤ}

def Below (w : Board) (r b v G : ℤ) := ∀ Q, 1 ≤ Q → b*v*Q ≤ G →
  Cross (w.down r) (2*b) (v*v) Q

def Clear (w : Board) (r L U : ℤ) :=
  Flat w.p L U 2 ∧ ∀ x, Band L U (2*x+r) → ¬ Turn (w.down r).p 2 x

theorem Clear.flat {L U : ℤ} (h : Clear w r L U)
    (hl : L ≤ 2*x+r-2*H) (hu : 2*x+r+2*H ≤ U) :
    Flat (w.down r).p (x-H) (x+H) 2 := by
  rintro a d ⟨hl',hu'⟩ hd _ ht
  have ha : Band L U (2*a+r) := ⟨by omega,by omega⟩
  rcases (show d=1 ∨ d=2 by omega) with rfl|rfl
  · have hf := h.1 _ 2 ha (by decide) two le_rfl
    simp only [Board.down,child,Fast] at hf ⊢
    rw [show 2*(a+1)+r=2*a+r+2 by ring,show 2*(a+1+1)+r=2*a+r+2+2 by ring]
    exact hf
  have ht := h.2 _ ha
  unfold Turn at ht;tauto

private theorem pilot_link {Q : ℤ} (h : Below w r b v G)
    (hb : 64 ≤ b*v) (hq : 1 ≤ Q) (he : b*v*Q ≤ G)
    (hl : w.lo ≤ c-40*(b*v)*G) (hu : c+40*(b*v)*G ≤ w.hi)
    (hc : Clear w r (c-40*(b*v)*G) (c+40*(b*v)*G)) :
    Pilot w.p (c-24*(b*v)*G) (c+24*(b*v)*G) r Q := by
  rintro x y z ⟨hx,hx'⟩ _ hr e hz ht hf
  let H := 2*b*(2*b*(v*v))*Q
  have hlim : 2*H ≤ 8*(b*v)*G := by
    have := mul_le_mul_of_nonneg_left he (by omega : 0 ≤ b*v)
    unfold H;linarith
  have hpos : 0 ≤ b*v*G := mul_nonneg (by omega)
    ((mul_nonneg (by omega) (by omega : 0 ≤ Q)).trans he)
  have ee : 2*(x/2)+r=x := by omega
  have f := hc.flat (x := x/2) (H := H) (by linarith) (by linarith)
  have eq : 2*(x/2+z)+r = y := by omega
  have ff : Fast (w.down r).p 1 (x/2) := by
    unfold Board.down Fast child
    simp only [show 2*(x/2)+r=x by omega,show 2*(x/2+1)+r=x+2 by omega]
    exact hf
  have t := h Q hq he (x/2) (x/2+z) (by omega) (by simpa using ht)
    (by change (w.lo+1-r)/2 ≤ x/2-H;have : w.lo ≤ x-2*H := by linarith
        omega)
    (by change x/2+H ≤ (w.hi-r)/2;have : x+2*H ≤ w.hi := by linarith
        omega) f ff
  simp only [Board.down,child,show 2*(x/2)+r=x by omega,eq] at t
  exact t

private theorem pilot_gap (hp : Function.Injective w.p) (h : Below w r b v G)
    (hg : 1 ≤ G) (hb : 64 ≤ b*v)
    (hl : w.lo ≤ c-40*(b*v)*G) (hu : c+40*(b*v)*G ≤ w.hi)
    (hc : Clear w r (c-40*(b*v)*G) (c+40*(b*v)*G)) :
    ∃ Q : ℤ, 1 ≤ Q ∧ G ≤ 2*(b*v)*Q ∧
      Pilot w.p (c-24*(b*v)*G) (c+24*(b*v)*G) r Q := by
  by_cases ht : G ≤ b*v
  · have hbg := mul_pos (by omega : 0 < b*v) (by omega : 0 < G)
    have f := clip hc.1 (a := c-24*(b*v)*G) (z := c+24*(b*v)*G) (by linarith) (by linarith)
    refine ⟨1,le_rfl,by linarith,?_⟩
    intro x y m hx hy _ he
    exact f.unit hp (by decide) two le_rfl x y m hx hy he
  let Q := G/(b*v)
  have hq : 1 ≤ Q := (Int.le_ediv_iff_mul_le (by omega : 0 < b*v)).mpr (by omega)
  have he : b*v*Q ≤ G := by rw [mul_comm]; exact Int.ediv_mul_le _ (by omega)
  have hr : G < (Q+1)*(b*v) := (Int.ediv_lt_iff_lt_mul
    (by omega : 0 < b*v)).mp (by unfold Q; omega)
  exact ⟨Q,hq,by nlinarith,pilot_link h hb hq he hl hu hc⟩


theorem gate (hp : Function.Injective w.p) (h4 : Guard w.p w.lo w.hi 2)
    (h : Below w r b v G) (hr : 0 ≤ r ∧ r < 2)
    (hg : 1 ≤ G) (hb : 64 ≤ b*v)
    (hl : w.lo ≤ c-40*(b*v)*G) (hu : c+40*(b*v)*G ≤ w.hi)
    (hc : Clear w r (c-40*(b*v)*G) (c+40*(b*v)*G)) :
    Across w.p (c-4*G) (c+4*G) 1 G := by
  obtain ⟨Q,hq,he,ch⟩ := pilot_gap hp h hg hb hl hu hc
  have hbg := mul_le_mul_of_nonneg_right hb (by omega : 0 ≤ G)
  have f := clip hc.1 (a := c-24*(b*v)*G) (z := c+24*(b*v)*G) (by linarith) (by linarith)
  let n := (4*(b*v)).toNat
  have hn : (n:ℤ) = 4*(b*v) := Int.toNat_of_nonneg (by omega)
  have core (x : ℤ) (hx : Band (c-4*G) (c+4*G) x) :
      Core (c-24*(b*v)*G) (c+24*(b*v)*G) (margin G n) x := by
    obtain ⟨_,_⟩ := hx
    unfold margin;rw [hn]
    exact ⟨by linarith,by linarith⟩
  intro x y z hx hy e hz ht hf
  have ez : y-x=z := by omega
  refine run (G := G) hp (h4.restrict (by linarith) (by linarith) le_rfl) f ch hr hq n x y
    ⟨fun _ => core x hx,fun _ => core y hy⟩ (by omega) (by rwa [ez]) ?_ hf
  rw [hn,ez];linarith

end Erdos195.Sail

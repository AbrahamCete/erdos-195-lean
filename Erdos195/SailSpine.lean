import Erdos195.SailRun
import Erdos195.TideBoard

/-!
# Doubly exponential comparison reach on a single spine

Only one normalized branch must pass through the full depth. At a node
we use all unit turns and all step-two turns, but after descending need
no information about the abandoned subtree.
-/

namespace Erdos195.Sail
open Chord Tide

variable {w : Board} {G Q H B r : ℤ}

def Calm (w : Board) := Flat w.p w.lo w.hi 2 ∧ Guard w.p w.lo w.hi 2

def Spine (w : Board) : ℕ → Prop
  | 0 => Calm w
  | n+1 => Calm w ∧ ∃ r : ℤ, (0 ≤ r ∧ r < 2) ∧ Spine (w.down r) n

def Reach (w : Board) (A G : ℤ) := Across w.p (w.lo+A) (w.hi-A) 1 G

private theorem pilot (c : Reach (w.down r) H Q) (hr : 0 ≤ r ∧ r < 2) :
    Pilot w.p (w.lo+2*H) (w.hi-2*H) r Q := by
  rintro x y m ⟨hl,hu⟩ ⟨hl',hu'⟩ hx he ho hm hf
  have ix : Core (w.down r).lo (w.down r).hi H (x/2) := by
    simp only [Core,Band,Board.down];omega
  have iy : Core (w.down r).lo (w.down r).hi H (y/2) := by
    simp only [Core,Band,Board.down];omega
  have h := c _ _ m ix iy (by omega) ho hm
  simp only [Board.down,child,Fast] at h
  rw [show 2*(x/2)+r=x by omega,show 2*(y/2)+r=y by omega,
    show 2*(x/2+1)+r=x+2 by omega] at h
  exact h hf

private theorem budget (hp : Function.Injective w.p) (e : Calm w)
    (hg : 1 ≤ G) (hb : 2 ≤ B) (hq : 1 ≤ Q) (hc : G ≤ 8*B*Q)
    (h₀ : 0 ≤ H) (h₁ : H ≤ 128*G*B)
    (hr : 0 ≤ r ∧ r < 2) (child : Pilot w.p (w.lo+H) (w.hi-H) r Q) :
    Reach w (256*G*B) G := by
  let n := (16*B).toNat
  have hn : (n:ℤ) = 16*B := Int.toNat_of_nonneg (by omega)
  have ht : margin G n + H ≤ 256*G*B := by
    unfold margin;rw [hn];nlinarith
  have f : Flat w.p (w.lo+H) (w.hi-H) 2 :=
    fun x t hx => e.1 _ _ (hx.shrink (by omega) (by omega))
  have g : Guard w.p (w.lo+H) (w.hi-H) 2 := e.2.restrict (by omega) (by omega) le_rfl
  rintro x y z ⟨_,_⟩ ⟨_,_⟩ he ho hu hf
  have hz : y-x=z := by omega
  refine run (G := G) hp g f child hr hq n x y ?_ (by omega) (by rwa [hz]) ?_ hf
  · unfold Pad Core Band;omega
  · rw [hz,hn,show 16*B*Q = 2*(8*B*Q) by ring];omega

private theorem shallow (hp : Function.Injective w.p) (e : Calm w)
    (hg : 1 ≤ G) (hb : 2 ≤ B) (hc : G ≤ 8*B) :
    Reach w (256*G*B) G := by
  refine budget (H := 0) (Q := 1) (r := 0) hp e hg hb le_rfl (by omega)
    le_rfl (by positivity) (by decide) ?_
  rw [add_zero,sub_zero]
  intro x y m ix iy _ he ho hm
  exact e.1.unit hp (by decide : (0:ℤ)<2) Beacon.two le_rfl x y m ix iy he ho hm


/-- At fixed linear margin the number of required spine levels is
doubly logarithmic in the desired reach. -/
theorem amplify (hp : Function.Injective w.p) {n : ℕ} (e : Spine w n)
    (hg : 1 ≤ G) (hb : 2 ≤ B) (hu : G ≤ B^(2^n)) : Reach w (256*G*B) G := by
  induction n generalizing w G B with
  | zero =>
    simp only [pow_zero,pow_one] at hu
    exact shallow hp e hg hb (by omega)
  | succ n ih =>
    obtain ⟨f,r,hr,sub⟩ := e
    by_cases hm : G ≤ 8*B
    · exact shallow hp f hg hb hm
    let Q := G/(4*B)
    have hq : 1 ≤ Q := (Int.le_ediv_iff_mul_le (by omega : 0 < 4*B)).mpr (by omega)
    have hq' : Q*(4*B) ≤ G := Int.ediv_mul_le _ (by omega : 4*B ≠ 0)
    have hc : G ≤ 8*B*Q := by
      have hh : G < (Q+1)*(4*B) := (Int.ediv_lt_iff_lt_mul
        (by omega : 0 < 4*B)).mp (by unfold Q; omega)
      have := mul_le_mul_of_nonneg_right (show Q+1 ≤ 2*Q by omega)
        (show 0 ≤ 4*B by omega)
      linarith
    have hu' : Q ≤ (B^2)^(2^n) := by
      rw [← pow_mul,← pow_succ']
      exact le_trans (le_mul_of_one_le_right (by omega : 0 ≤ Q)
        (show 1 ≤ 4*B by omega)) (hq'.trans hu)
    have child := ih (w := w.down r) (child_inj hp r) sub hq (by nlinarith) hu'
    refine budget hp f hg hb hq hc (by positivity) ?_ hr (pilot child hr)
    have := mul_le_mul_of_nonneg_left hq' (show 0 ≤ 128*B by positivity)
    linarith

end Erdos195.Sail

import Erdos195.EscapeClimb

/-!
# An observer with just one earlier anchor

For an anchored ray, even one sufficiently far rise at an odd column
produces another such rise farther out. This makes the even phase
uniform over all scales preserving the anchor. No bound on how long
it takes to see any of the other small columns is used.
-/

namespace Erdos195.Lane

open Escape Inward

def Still (p : Ranking) : Prop :=
  ∀ x t : ℤ, 1 ≤ x → 0 < t → x+2*t ≤ 5*x → ThinStep (2^59) t →
    p (x+2*t) < p (x+t) → p (x+t) < p x → False

structure Anchor (p : Ranking) : Prop where
  inj : Function.Injective p
  up : Up p
  still : Still p
  first : ∀ x : ℤ, 0 < x → p 0 < p x

variable {p : Ranking} {x : ℤ}

theorem Anchor.lift (h : Anchor p) (k : ℕ) : Anchor (zoom p k 0) := by
  refine ⟨zoom_inj h.inj _ _,h.up.zoom _ le_rfl,?_,?_⟩
  · intro a t ha ht hu he
    simp only [zoom,add_zero]
    have hd : (0:ℤ) < 2^k := by positivity
    rw [show (2:ℤ)^k*(a+2*t) = 2^k*a+2*(2^k*t) by ring,mul_add]
    refine h.still _ _ (by have := mul_pos hd (show 0 < a by omega); omega)
      (mul_pos hd ht) ?_ ?_
    · have hq := mul_le_mul_of_nonneg_left hu hd.le
      rwa [show (2:ℤ)^k*(a+2*t) = 2^k*a+2*(2^k*t) by ring,
          show (2:ℤ)^k*(5*a) = 5*(2^k*a) by ring] at hq
    · obtain ⟨i,z,hz,hz'⟩ := he
      exact ⟨k+i,z,hz,by rw [pow_add,hz',mul_assoc]⟩
  · intro x hx
    simpa [zoom] using h.first (2^k*x) (by positivity)

theorem Anchor.stalled (h : Anchor p) : Stalled p 1 0 := by
  intro x t hx ht hu he
  obtain ⟨i,z,hz,he⟩ := he
  have hh : width 0 16 ≤ 2^59 := by decide
  exact h.still _ _ hx ht (by simpa using hu) ⟨i,z,hz.trans hh,he⟩

theorem Anchor.road (h : Anchor p) : Road p := h.stalled.road h.inj h.up le_rfl

theorem Anchor.gate (h : Anchor p) (hx : 10^17 ≤ x) : Gate p x := by
  have hw : fee 0 16 ≤ (10:ℤ)^17 := by decide
  have hq := h.stalled.gate h.inj h.up le_rfl 0 0 x (by simp; omega)
  rwa [show zoom p 0 0 = p by funext a; simp [zoom]] at hq

theorem Anchor.pulse (h : Anchor p) (hx : 10^17+4 ≤ x) (hb : x%2 = 1)
    (hr : p x < p (x+1)) :
    ∃ z : ℤ, x < z ∧ z%2 = 1 ∧ p z < p (z+1) := by
  obtain ⟨H,hh,w⟩ := (h.gate (x := x-4) (by omega)).grid
  obtain ⟨b,hl,_,_,hp⟩ := w.thicken (x := x) le_rfl hh hr
  let a (i : ℤ) := b+2*i
  obtain ⟨i,j,k,hi,hu,hj,hv,hk,hw,u,v⟩ :=
    lanes (fun i => p (2*a i)) (fun i => p (3*a i))
      (fun _ _ hz => by have := h.inj hz; unfold a at this; omega)
      (fun _ _ hz => by have := h.inj hz; unfold a at this; omega)
  have hc : p (a i) < p (2*a i) := (h.gate (x := a i) (by unfold a; omega)).low
    (by unfold a; omega) (by unfold a; omega) (by unfold a; omega) (hp i hi hu) u
    (by unfold a; omega) (by unfold a; omega) (by unfold a; omega)
  have hd := h.gate (x := 2*a i) (by unfold a; omega)
  have hf : ¬p (2*a i) < p (2*a i+1) := by
    intro he
    have hh' : p (2*a i) < p (3*a i) := hd.low
      (by unfold a; omega) (by unfold a; omega) (by unfold a; omega) he v
      (by unfold a; omega) (by unfold a; omega) (by unfold a; omega)
    have hq := h.up 0 (a i) le_rfl (by unfold a; omega)
    simp only [zero_add] at hq
    exact hq (h.first _ (by unfold a; omega)) hc hh'
  have hg := (hd.either le_rfl (by decide : (0:ℤ) < 1) (by decide)).resolve_left hf
  exact ⟨2*a i+1,by unfold a; omega,by omega,by simpa [add_assoc] using hg⟩

theorem Anchor.unit (h : Anchor p) (hs : Phase p 0) (hx : 10^17+4 ≤ x) (he : x%2 = 0) :
    p x < p (x+1) := by
  refine (h.gate (x := x) (by omega) |>.either le_rfl (by decide : (0:ℤ) < 1)
    (by decide)).resolve_right ?_
  intro hn
  have hh (n : ℕ) : ∃ z : ℤ, x+n < z ∧ z%2 = 1 ∧ p z < p (z+1) := by
    induction n with
    | zero => exact ⟨x+1,by omega,by omega,by simpa [add_assoc] using hn⟩
    | succ n ih =>
      obtain ⟨y,hy,hb,hr⟩ := ih
      obtain ⟨z,hz,hz',h₁⟩ := h.pulse (by omega) hb hr
      exact ⟨z,by omega,hz',h₁⟩
  obtain ⟨T,ht⟩ := hs.sign
  obtain ⟨z,hz,hz',hr⟩ := hh T.toNat
  have := (ht z (by omega)).mp hr
  omega

end Erdos195.Lane

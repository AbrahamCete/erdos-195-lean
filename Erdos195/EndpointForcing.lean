import Erdos195.EndpointChord
import Erdos195.Radial

/-! # A bounded four with a unit endpoint error on every lattice -/

namespace Erdos195.Endpoint
open Chord

variable {p : Ranking} {x L U D : ℤ}

def Miss (p : Ranking) (L U D : ℤ) :=
  ∃ x y z w : ℤ, Band L U x ∧ Band L U y ∧ Band L U z ∧ Band L U w ∧
    Shape D x y z w ∧ |x+w-y-z| = 1 ∧ Rise p x y z w

theorem Hit.miss (h : Hit p L U D) (hf : FourFree p) : Miss p L U D := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hs,hr⟩ := h
  refine ⟨a,b,c,d,ha,hb,hc,hd,hs,?_,hr⟩
  have he : a+d-b-c ≠ 0 := by
    intro he
    have hu := hf a b hr.1
    unfold Shape Tilt at hs
    rw [show 2*b-a = c by omega,show 3*b-2*a = d by omega] at hu
    exact hu hr.2.1 hr.2.2
  unfold Shape Tilt at hs
  simp only [abs_le] at hs
  rw [abs_eq_max_neg]
  omega

theorem Miss.widen {L' U' D' : ℤ} (h : Miss p L U D)
    (hl : L' ≤ L) (hu : U ≤ U') (hd : D ≤ D') : Miss p L' U' D' := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd',hs,he,hr⟩ := h
  refine ⟨a,b,c,d,ha.shrink hl hu,hb.shrink hl hu,hc.shrink hl hu,hd'.shrink hl hu,
    ?_,he,hr⟩
  unfold Shape Tilt at *
  omega

theorem forced (hp : Function.Injective p) (x : ℤ)
    (h4 : Guard p (x-radius p x) (x+radius p x) 2) :
    Hit p (x-radius p x-23) (x+radius p x+27) 5 := by
  by_contra hn
  have h := flat hp hn
  rw [sub_add_cancel, add_sub_cancel_right] at h
  exact not_flat (x := x) hp (by unfold Core Band; omega) h4 h

/-- Only odd steps in the rank-dependent window enter the guard. -/
theorem one_or_two (hp : Function.Injective p) (x : ℤ)
    (h4 : Guard p (x-radius p x) (x+radius p x) 2) :
    ∃ a t : ℤ, |a-x| ≤ radius p x ∧ (t = 1 ∨ t = 2) ∧
      ((p a < p (a+t) ∧ p (a+t) < p (a+2*t)) ∨
       (p (a+2*t) < p (a+t) ∧ p (a+t) < p a)) := by
  have h := not_flat (x := x) hp (by unfold Core Band; omega) h4
  unfold Flat at h
  push Not at h
  obtain ⟨a,t,⟨hl,hu⟩,ht,_,hb,he⟩ := h
  have h₁ := hp.ne (show a ≠ a+t by omega)
  have h₂ := hp.ne (show a+t ≠ a+2*t by omega)
  unfold Fast at he
  rw [show a+t+t = a+2*t by omega] at he
  exact ⟨a,t,abs_le.mpr ⟨by omega,by omega⟩,by omega,by omega⟩

/-- In a four-free ranking, every full arithmetic lattice contains a
four with two equal gaps of size 1 to 5 and a unit error at one end,
in lattice units. Both signs of the lattice mesh are allowed. -/
theorem lattice (hp : Function.Injective p) (hf : FourFree p)
    (r : ℤ) {d : ℤ} (hd : d ≠ 0) (x : ℤ) :
    let q := fun i : ℤ => p (r+d*i)
    Miss q (x-radius q x-23) (x+radius q x+27) 5 := by
  have h := affine_fourFree hf r d
  exact (forced (affine_inj hp r hd) x (Guard.of_free h)).miss h

end Erdos195.Endpoint

import Erdos195.TorqueSwitches
import Erdos195.TorquePanelGate

/-!
# Sending through the actual seam

The common dyadic class controls a pair of opposed switches. For
the original split we may need to select another switch on the
*same* triple and mesh. Its source is on the correct arm.
-/

namespace Erdos195.Torque
open Sprocket

structure Swing (p : Ranking) (T : ℕ) (i h : ℤ) : Prop where
  inside : i.natAbs ≤ 1
  large : i.natAbs + 2 ≤ h.natAbs
  small : h.natAbs ≤ 26
  turn : p (i-2*h) < p (i-h)
  target : T < p (i-h)
  mirror : T < p (i+h)

variable {p : Ranking} {T : ℕ} {i h : ℤ}

theorem Swing.flip (t : Swing (Torque.flip p) T i h) : Swing p T (-i) (-h) := by
  obtain ⟨a,b,c,x,y,z⟩ := t
  refine ⟨by simpa,by simpa,by simpa,?_,?_,?_⟩
  · rw [show -i-2*(-h) = -(i-2*h) by omega,show -i- -h = -(i-h) by omega]
    exact x
  · rw [show -i- -h = -(i-h) by omega]
    exact y
  rw [show -i+ -h = -(i+h) by omega]
  exact z

theorem gate (a : Function.Injective p) (f : FourFree p) (b : Peak p T) :
    ∃ i h, Swing p T i h ∧ (0 ≤ i ↔ 0 < h) := by
  by_contra n
  apply testGate (frame a b) (safe a b f)
  rintro i h _ _ _ ⟨u,v,w,e,rfl,rfl,rfl⟩
  change mark p T (i-2*h) < mark p T (i-h) → mark p T 64 < mark p T (i-h) →
    mark p T 64 < mark p T (i+h) → False
  rw [lower (show (i-2*h).natAbs ≤ 54 by omega),lower (show (i-h).natAbs ≤ 54 by omega),
    lower (show (i+h).natAbs ≤ 54 by omega),upper]
  intro x y z
  exact n ⟨i,h,⟨u,v,by omega,by omega,by omega,by omega⟩,e⟩

theorem sides (a : Function.Injective p) (f : FourFree p) (b : Peak p T) (s : ℤ) :
    ∃ i h, Swing p T i h ∧ (s ≤ i ↔ 0 < h) := by
  by_cases z : s = 0
  · subst s; exact gate a f b
  by_cases o : s = 1
  · obtain ⟨i,h,w,t⟩ := gate (flip_inj a) (flip_free f) (flip_peak b)
    have := w.large
    exact ⟨-i,-h,w.flip,by omega⟩
  obtain ⟨v,u,x,y⟩ := switches a f b
  have pos : 0 < v := by simp at u; omega
  by_cases g : s < 0
  · obtain ⟨i,h,n,⟨l,r,k,e⟩,m,q,w⟩ := x
    have d : 0 < h := e.symm ▸ mul_pos pos (by omega)
    exact ⟨i,h,⟨l,r,k,m,q,w⟩,by omega⟩
  obtain ⟨i,h,n,⟨l,r,k,e⟩,m,q,w⟩ := y
  have d : h < 0 := e.symm ▸ mul_neg_of_neg_of_pos (by omega : -v < 0) (by omega)
  exact ⟨i,h,⟨l,r,k,m,q,w⟩,by omega⟩

end Erdos195.Torque

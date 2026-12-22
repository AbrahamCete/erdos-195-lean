import Erdos195.WharfBearing

/-! # Quadratically many distinct inversions in the tail at every rank cut -/

namespace Erdos195.Wharf
open Finset Erdos195.RayMerge

variable {p : Ranking} {D : Finset ℤ} {s t X Y : Finset ℕ}
    {z e : ℤ} {x y k n l m : ℕ} {b : Bool}

def Plenty (p : Ranking) (D : Finset ℤ) (m : ℕ) :=
  ∃ (c : ℤ) (W : Finset (ℤ × ℤ)), (c = 1 ∨ c = -1) ∧ m ≤ #W ∧
    ∀ a ∈ W, Signal p D c a.1 a.2

theorem Dock.plenty (h : Dock p D ∅ ∅ ∅ 2 k n m) (a : Function.Injective p) :
    Plenty p D (k*(n-10*k)) := by
  obtain ⟨z,e,s,t,X,Y,b,c,w⟩ := signed h
  obtain ⟨W,_,g,q⟩ := w.area
  refine ⟨_,W.image (lift z e b),axis_unit c.sign b,?_,?_⟩
  · rw [card_image_of_injective _ (lift_inj z c.sign b)]
    rwa [show 10*k = tax 2 (2*k) ∅ ∅ ∅ by simp only [tax,card_empty];omega]
  intro d u
  obtain ⟨⟨x,y⟩,v,rfl⟩ := mem_image.mp u
  exact c.read a (q _ v)

/-- Choose the sign once. Each listed ordered pair (u,v) is new,
the signed gap v−u points along that sign, and v arrives before u.
The two previous sites are old in order and the two before those new. -/
theorem inversions (a : Function.Injective p) (e : FourFree p) (h : Prefix p D)
    (w : 80*k ≤ #D) : Plenty p D (10*k^2) := by
  by_cases d : 0 < k
  · have g := dock (k:=k) (n:=20*k) (m:=40*k) (r:=2)
      a e h (by omega) (by omega) (by omega) (by omega) d (by decide) ∅ ∅ ∅
    rw [show 10*k^2 = k*(20*k-10*k) by rw [show 20*k-10*k = 10*k by omega];ring]
    exact g.plenty a
  exact ⟨1,∅,Or.inl rfl,by rw [show k=0 by omega];simp,by simp⟩

theorem initial_prefix (f : ℕ ≃ ℤ) (m : ℕ) : Prefix f.symm ((range m).image f) := by
  intro x a y t
  obtain ⟨i,u,rfl⟩ := mem_image.mp a
  rw [Equiv.symm_apply_apply]
  have v : f.symm y ∉ range m := fun q => t (mem_image.mpr ⟨_,q,f.apply_symm_apply _⟩)
  rw [mem_range] at u v
  omega

theorem initial (f : ℕ ≃ ℤ) (h : ¬ HasMonotoneAP f 4) (m : ℕ) :
    Plenty f.symm ((range m).image f) (10*(m/80)^2) := by
  apply inversions f.symm.injective ((fourFree_iff f).mpr h)
  · exact initial_prefix f m
  rw [card_image_of_injective _ f.injective,card_range]
  omega

end Erdos195.Wharf

import Erdos195.WharfBraid

/-! # A linear private fleet in every global prefix -/

namespace Erdos195.Wharf
open Finset Erdos195.RayMerge

variable {p : Ranking} {D : Finset ℤ} {s t X Y : Finset ℕ}
    {z e : ℤ} {x y k n l m : ℕ} {b : Bool}

variable {f : ℕ → ℕ} {i j : ℕ}

def Fleet (p : Ranking) (D : Finset ℤ) (k : ℕ) :=
  ∃ (c : ℤ) (W : Finset (ℤ × ℤ)), (c = 1 ∨ c = -1) ∧ #W = k ∧
    (∀ a ∈ W, Signal p D c a.1 a.2) ∧ Set.InjOn gap (W : Set (ℤ × ℤ)) ∧
    ∀ a ∈ W, ∀ b ∈ W, ∀ w, Six a w → Six b w → a = b

theorem Braid.fleet (d : Braid p D z e s t b X f) (a : Function.Injective p) :
    Fleet p D #X := by
  let L (x : ℕ) := lift z e b (x,f x)
  have l : Function.Injective L := fun i j h => congrArg Prod.fst (lift_inj z d.frame.sign b h)
  refine ⟨axis e b,X.image L,axis_unit d.frame.sign b,card_image_of_injective X l,?_,?_,?_⟩
  · intro w q
    obtain ⟨x,u,rfl⟩ := mem_image.mp q
    exact d.frame.read a (d.occ x u)
  · intro u h v g t
    obtain ⟨x,i,rfl⟩ := mem_image.mp h
    obtain ⟨y,j,rfl⟩ := mem_image.mp g
    have ne : axis e b ≠ 0 := by have := axis_unit d.frame.sign b;omega
    unfold L at t
    rw [gap_lift,gap_lift] at t
    exact congrArg L (d.noMeet.steps i j (mem_singleton_self _) (mem_singleton_self _)
      (Int.ofNat_inj.mp (mul_left_cancel₀ ne t))).1
  intro u h v g w p q
  obtain ⟨x,i,rfl⟩ := mem_image.mp h
  obtain ⟨y,j,rfl⟩ := mem_image.mp g
  exact congrArg L (d.unique i j p q)

/-- One in 116, including the two old anchors and four future sites
in the disjointness requirement. No control of the spatial diameter. -/
theorem fleet (a : Function.Injective p) (e : FourFree p) (h : Prefix p D)
    (w : 116*k ≤ #D) : Fleet p D k := by
  by_cases d : 0 < k
  · have g := dock (k:=k) (n:=29*k) (m:=58*k) (r:=2)
      a e h (by omega) (by omega) (by omega) (by omega) d (by decide) ∅ ∅ ∅
    obtain ⟨z,e,s,t,X,Y,b,c,u⟩ := signed g
    obtain ⟨f,i,j,q⟩ := u.linear le_rfl
    have v : Braid p D z e s t b X f := ⟨c,i,j,fun x l => (q x l).2⟩
    rw [← u.height]
    exact v.fleet a
  exact ⟨1,∅,Or.inl rfl,by rw [card_empty];omega,by simp,by simp,by simp⟩

theorem permutation (f : ℕ ≃ ℤ) (h : ¬ HasMonotoneAP f 4) (m : ℕ) :
    Fleet f.symm ((range m).image f) (m/116) := by
  apply fleet f.symm.injective ((fourFree_iff f).mpr h)
  · exact initial_prefix f m
  rw [card_image_of_injective _ f.injective,card_range]
  omega

end Erdos195.Wharf

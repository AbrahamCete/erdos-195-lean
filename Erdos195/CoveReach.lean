import Erdos195.CoveShort

/-! # A close same-color pair generates a medium distance -/

namespace Erdos195.Cove
open Erdos195.Gale Finset

variable {p : Ranking} {T : ℕ} {l r x y d : ℤ}

private theorem onward (w : Field p T l r)
    (hl : l+32*d ≤ x) (hr : x+32*d ≤ r)
    (h : x ≠ y) (hu : 2*|y-x| ≤ d) (ho : x%2=y%2)
    (he : paint p T y = paint p T x) :
    ∃ z, z%2=x%2 ∧ paint p T z = paint p T x ∧
      2*|y-x| ≤ |z-x| ∧ |z-x| ≤ 3*|y-x| ∧ (x<y ↔ x<z) := by
  let u := y-x
  have hn : u ≠ 0 := by unfold u;omega
  have g := abs_le.mp (show |y-x| ≤ d/2 by omega)
  rcases echo (x := x) w hn (by unfold Inside u;omega) (by unfold Inside u;omega)
    (by rw [show x+u=y by unfold u;omega];exact he.symm) with e|e
  · have eq : |x+2*u-x| = 2*|y-x| := by rw [add_sub_cancel_left,abs_mul];norm_num [u]
    have := abs_nonneg (y-x)
    exact ⟨x+2*u,by omega,e.symm,by omega,by omega,by unfold u;omega⟩
  · have eq : |x+3*u-x| = 3*|y-x| := by rw [add_sub_cancel_left,abs_mul];norm_num [u]
    have := abs_nonneg (y-x)
    exact ⟨x+3*u,by unfold u;omega,e.symm,by omega,by omega,by unfold u;omega⟩

/-- Starting with the short pair, travel in its direction until a
distance between half and three halves of the odd step is reached. -/
theorem reach (w : Field p T l r)
    (hl : l+32*d ≤ x) (hr : x+32*d ≤ r)
    (h : x ≠ y) (hu : 2*|y-x| ≤ d) (ho : x%2=y%2)
    (he : paint p T y = paint p T x) :
    ∃ z, z%2=x%2 ∧ paint p T z = paint p T x ∧
      d < 2*|z-x| ∧ 2*|z-x| ≤ 3*d ∧ (x<y ↔ x<z) := by
  classical
  let S := (Icc (x-d) (x+d)).filter fun i =>
    i ≠ x ∧ 2*|i-x| ≤ d ∧ x%2=i%2 ∧ paint p T i = paint p T x ∧ (x<y ↔ x < i)
  have := abs_le.mp (show |y-x| ≤ d/2 by omega)
  have hy : y ∈ S := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h.symm,hu,ho,he,Iff.rfl⟩
  obtain ⟨i,hi,g⟩ := S.exists_max_image (fun z => |z-x|) ⟨y,hy⟩
  obtain ⟨_,u,v,t,o,e⟩ := mem_filter.mp hi
  obtain ⟨z,z₀,z₁,z₂,z₃,z₄⟩ := onward w hl hr u.symm v t o
  refine ⟨z,z₀,z₁,?_,by omega,e.trans z₄⟩
  by_contra! hbad
  have := abs_le.mp (show |z-x| ≤ d/2 by omega)
  have hpos := abs_pos.mpr (sub_ne_zero.mpr u)
  have nz : z ≠ x := sub_ne_zero.mp (abs_pos.mp (by omega : 0 < |z-x|))
  have := g z (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨by omega,by omega⟩,nz,hbad,z₀.symm,z₁,e.trans z₄⟩)
  omega

end Erdos195.Cove

import Erdos195.WharfDock

/-! # A signed initial pair forces a specific future inversion -/

namespace Erdos195.Wharf
open Finset Erdos195.RayMerge

variable {p : Ranking} {D : Finset ℤ} {s t : Finset ℕ}
    {z e : ℤ} {x y : ℕ} {b : Bool}

def ray (p : Ranking) (z e : ℤ) : Ray := fun i => p (z+e*i)
def joint (p : Ranking) (z e : ℤ) (x y : ℕ) :=
  ray p z e x < ray p (z-e) (-e) y

/-- The order on the four central sites is exactly 1243. The next
two sites from the earlier endpoint on its other side are also new. -/
def Signal (p : Ranking) (D : Finset ℤ) (c u v : ℤ) :=
  let d := v-u
  c*d > 0 ∧ u-2*d ∈ D ∧ u-d ∈ D ∧ u-3*d ∉ D ∧ u-4*d ∉ D ∧ u ∉ D ∧ v ∉ D ∧
  p (u-2*d) < p (u-d) ∧ p (u-d) < p v ∧ p v < p u

structure Frame (p : Ranking) (D : Finset ℤ) (z e : ℤ) (s t : Finset ℕ) : Prop where
  sign : e = 1 ∨ e = -1
  outer : ∀ i : ℕ, i ∈ s ↔ z+e*i ∈ D
  inner : ∀ i : ℕ, i ∈ t ↔ z-e+(-e)*i ∈ D

theorem Frame.flip (c : Frame p D z e s t) : Frame p D (z-e) (-e) t s :=
  ⟨by rcases c.sign with f|f <;> simp [f],c.inner,by
    intro i;simpa only [sub_neg_eq_add,sub_add_cancel,neg_neg] using c.outer i⟩

theorem Frame.signal (c : Frame p D z e s t)
    (i : x ∈ s) (j : y ∈ t) (u : site x y 0 ∉ s) (v : site x y 1 ∉ s)
    (w : site y x 0 ∉ t) (g : site y x 1 ∉ t)
    (a : ray p (z-e) (-e) y < ray p z e x) (m : Back (ray p z e) x y) :
    Signal p D e (z+e*site x y 0) (z+e*site x y 1) := by
  let U := z+e*site x y 0
  let V := z+e*site x y 1
  have E : U - (V-U) = z+e*x := by unfold U V site stride;push_cast;ring
  have F : U - 2*(V-U) = z-e+(-e)*y := by unfold U V site stride;push_cast;ring
  have G : U - 3*(V-U) = z-e+(-e)*site y x 0 := by unfold U V site stride;push_cast;ring
  have H : U - 4*(V-U) = z-e+(-e)*site y x 1 := by unfold U V site stride;push_cast;ring
  change Signal p D e U V
  simp only [Signal,E,F,G,H]
  refine ⟨?_,(c.inner _).mp j,(c.outer _).mp i,mt (c.inner _).mpr w,mt (c.inner _).mpr g,
    mt (c.outer _).mpr u,mt (c.outer _).mpr v,a,m⟩
  unfold U V
  rcases c.sign with rfl|rfl <;> simp only [site,stride] <;> omega

end Erdos195.Wharf

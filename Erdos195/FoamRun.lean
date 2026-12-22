import Erdos195.FoamTrain

/-! # Co-landing arithmetic runs of actual anchored words -/

namespace Erdos195.Foam
open Erdos195.Cable Erdos195.Crane Finset

open Erdos195.RayMerge Erdos195.Bow

variable {p : Ranking} {x z d : ℤ} {k g y : ℕ}

/-- The anchor moves by −(k+1)g and the step by +g in lattice units.
The site k+1 steps after the anchor is therefore fixed throughout the run. -/
def Run (p : Ranking) (x d : ℤ) (k g N t : ℕ) :=
  ∀ i : ℕ, i ≤ N → Word p (x-d*((k+1)*g*i : ℕ)) d k (t+g*i)

def Strong (p : Ranking) (x d : ℤ) (k g : ℕ) := ∀ N : ℕ, Heavy (Run p x d k g N)

theorem Strong.expand (v : Strong p x d k g) (b : ℕ) : Strong p x d k (g*b) := by
  intro N
  apply (v (b*N)).mono
  intro t h i l
  simpa only [mul_assoc] using h (b*i) (Nat.mul_le_mul_left b l)

theorem Strong.word (v : Strong p x d k g) : Heavy (Word p x d k) := by
  apply (v 0).mono
  intro t h
  simpa using h 0 le_rfl

theorem read (u : Mark (RayMerge.right (fun i => p (z+d*i)))
      (RayMerge.left (fun i => p (z+d*i))) k y g)
    (w : ∀ i : ℕ, g-(y+1) ≤ i →
      RayMerge.left (fun i => p (z+d*i)) y < RayMerge.right (fun i => p (z+d*i)) i) :
    Word p (z-d*(y+1)) d k g := by
  have v := put u w
  unfold Word at *
  dsimp only at *
  rw [one_mul,one_mul,one_mul,
    show z+d*(-1-(y:ℤ))=z-d*(y+1) by ring,
    show z+d*(-1-(y:ℤ)+g)=z-d*(y+1)+d*g by ring,
    show z+d*(-1-(y:ℤ)+2*g)=z-d*(y+1)+d*(2*g) by ring,
    show z+d*(-1-(y:ℤ)+3*g)=z-d*(y+1)+d*(3*g) by ring] at v
  exact v

theorem Fan.strong (v : Fan (RayMerge.right (fun i => p (z+d*i))) k ((k+1)*g) (y+1))
    (a : Function.Injective p) (h : FourFree p) (w : d ≠ 0) (l : 0 < k) (u : k ≤ 2) :
    Strong p (z-d*(y+1)) d k g := by
  let q : Ranking := fun i => p (z+d*i)
  have f : Function.Injective q := affine_inj a z w
  have b : FourFree q := affine_fourFree h z d
  have ai := right_inj f
  have bi := left_inj f
  obtain ⟨_,_,e⟩ := (merge_iff ai bi).mp ⟨q,f,b,Same.refl _,Same.refl _⟩
  intro N
  let W := y+(k+1)*g*N+1
  let V := (range W).sup (RayMerge.left q)
  have r := ai.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at r
  obtain ⟨L,late⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp r (V+1))
  apply ((v.train ai bi e l u N).late (L+W)).mono
  rintro t ⟨large,seq⟩ i hi
  have j := Nat.mul_le_mul_left ((k+1)*g) hi
  have small : y+(k+1)*g*i < W := by unfold W;omega
  have low : RayMerge.left q (y+(k+1)*g*i) ≤ V := le_sup (f := RayMerge.left q) (mem_range.mpr small)
  have valid := read (p := p) (z := z) (d := d) (seq i hi) (fun n hn =>
    low.trans_lt (late n (by omega)))
  convert valid using 1
  push_cast
  ring

end Erdos195.Foam

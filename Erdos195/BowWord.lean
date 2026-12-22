import Erdos195.BowPassage

/-! # A harmonic subseries of exact anchored words on a physical lattice -/

namespace Erdos195.Bow
open Erdos195.Cable Erdos195.RayMerge Finset

/-- The anchor is visited first. The last three sites have either a
peak or a valley, as determined by k. -/
def Word (p : Ranking) (z d : ℤ) (k t : ℕ) :=
  let a := p z
  let b := p (z+d*t)
  let c := p (z+d*(2*t))
  let e := p (z+d*(3*t))
  0 < t ∧ a < b ∧ a < c ∧ a < e ∧
    if k = 1 then b < c ∧ e < c else c < b ∧ c < e

variable {p : Ranking} {k y t : ℕ} {d : ℤ}

theorem put (h : Mark (RayMerge.right p) (RayMerge.left p) k y t)
    (l : ∀ i : ℕ, t-(y+1) ≤ i → RayMerge.left p y < RayMerge.right p i) :
    Word p (-1-y) 1 k t := by
  obtain ⟨s,_,_,w⟩ := h
  have v := l (t-(y+1)) le_rfl
  have u := l (t-(y+1)+t) (by omega)
  have f := l (t-(y+1)+2*t) (by omega)
  unfold Word
  dsimp only
  rw [one_mul,one_mul,one_mul,show -1-(y:ℤ)+t = ↑(t-(y+1):ℕ) by omega,
    show -1-(y:ℤ)+2*t = ↑(t-(y+1)+t:ℕ) by omega,
    show -1-(y:ℤ)+3*t = ↑(t-(y+1)+2*t:ℕ) by omega]
  refine ⟨by omega,v,u,f,?_⟩
  split
  next q => simp only [q,↓reduceIte] at w;exact w
  next q => simp only [q,↓reduceIte] at w;exact ⟨w.1,w.2.1⟩

theorem translate (a : Function.Injective p) (z : ℤ) (w : d ≠ 0)
    (v : Heavy (Mark (RayMerge.right (fun i => p (z+d*i)))
      (RayMerge.left (fun i => p (z+d*i))) k y)) :
    Heavy (Word p (z-d*(y+1)) d k) := by
  let q : Ranking := fun i => p (z+d*i)
  have g := (right_inj (affine_inj a z w)).tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at g
  obtain ⟨N,r⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp g (RayMerge.left q y+1))
  refine (v.late (N+y+1)).mono ?_
  rintro t ⟨m,e⟩
  have u := put (p := q) e (fun i l => r i (by omega))
  unfold Word q at *
  dsimp only at *
  rw [one_mul,one_mul,one_mul,
    show z+d*(-1-(y:ℤ))=z-d*(y+1) by ring,
    show z+d*(-1-(y:ℤ)+t)=z-d*(y+1)+d*t by ring,
    show z+d*(-1-(y:ℤ)+2*t)=z-d*(y+1)+d*(2*t) by ring,
    show z+d*(-1-(y:ℤ)+3*t)=z-d*(y+1)+d*(3*t) by ring] at u
  exact u

end Erdos195.Bow

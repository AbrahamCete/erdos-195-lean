import Erdos195.KeelPull

/-! # Recording the temporal orientation and an arbitrary extra colour -/

namespace Erdos195.Keel

open Erdos195.RayMerge

abbrev Token (N : ℕ) (κ : Type) := Fin (N+1) × Fin (N+1) × Bool × κ

variable {ι κ : Type} {K N k d z : ℕ} {A : Ray} {s : Bool} {C : ℕ → ℕ → κ}

/-- s gives the comparison of the last pair, t the preceding comparison. -/
structure Trace (A : Ray) (s t : Bool) (C : ℕ → ℕ → κ) (c : κ) (x y : ℕ) : Prop where
  last : Gate A s x y
  first : Sign t (A x) (A (x+(x+y+1)))
  colour : C x y = c

def Fits (K : ℕ) (A : Ray) (s : Bool) (C : ℕ → ℕ → κ) (d z : ℕ) (u : Token N κ) :=
  let a := u.1.val
  let h := u.2.1.val
  Frame K N a h ∧ Trace A s u.2.2.1 C u.2.2.2 (first a d z) (other a h d z)

theorem covers.fits (f : covers K N) (ha : Function.Injective A) (ca : RayMerge.Clean A)
    (s : Bool) (C : ℕ → ℕ → κ) (hz : z < d) :
    ∃ u : Token N κ, Fits K A s C d z u := by
  obtain ⟨a,h,v,g⟩ := f.ray ha ca s z (show 0 < d by omega)
  let x := first a d z
  let y := other a h d z
  have t := v.2.2
  have ne := ha.ne (show x ≠ x+(x+y+1) by omega)
  rcases lt_or_gt_of_ne ne with ht | ht
  · exact ⟨(⟨a,by omega⟩,⟨h,by omega⟩,true,C x y),v,v.gate hz g,
      by simpa only [Sign,↓reduceIte] using ht,rfl⟩
  exact ⟨(⟨a,by omega⟩,⟨h,by omega⟩,false,C x y),v,v.gate hz g,
    by simpa only [Sign,Bool.false_eq_true,↓reduceIte] using ht,rfl⟩

/-- All the k-by-k endpoint products use the same outer dilation,
inner offset and microstep. The profile of each ray is constant over
its own product. The witness frame may depend on the ray. -/
def Fleet (K N k : ℕ) (A : ι → Ray) (s : ι → Bool) (C : ι → ℕ → ℕ → κ) (d z δ : ℕ) :=
  ∀ i, ∃ a h : ℕ, ∃ t : Bool, ∃ c : κ, Frame K N a h ∧
    ∀ u v : ℕ, u < k → v < k →
      let x := first a d z+δ*u
      let y := other a h d z+δ*v
      d ≤ x ∧ K*(x+1) ≤ y ∧ Trace (A i) (s i) t (C i) c x y

end Erdos195.Keel

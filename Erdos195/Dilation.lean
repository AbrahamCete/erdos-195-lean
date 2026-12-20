import Erdos195.DirectionCertificate

/-! # Ternary dilation of a rise in a directional order -/

namespace Erdos195
namespace Direction

theorem end_dilation {R : RelationZ} (h : Band R 56) (hr : R 0 1) : R 0 3 :=
  (h.total (show (0:ℤ) ≠ 3 by decide)).resolve_right
    (fun h₀ => impossible ⟨R,h,hr,h₀⟩)

end Direction

namespace Directional

variable {R : RelationZ} {a d : ℤ}

theorem band (h : Directional R) (n : ℕ) : Direction.Band R n := by
  refine ⟨h.toLine,?_,?_⟩
  · intro x y z _ _ hxy he
    have hh := h.falling z (x-y) (by omega)
    rw [show z+2*(x-y) = x by omega, show z+(x-y) = y by omega] at hh
    exact hh
  · intro x y z w _ _ hxy he hf
    have hh := h.rising x (y-x) (by omega)
    rw [show x+(y-x) = y by omega, show x+2*(y-x) = z by omega,
      show x+3*(y-x) = w by omega] at hh
    exact hh

/-- Pull back along an increasing arithmetic lattice. -/
theorem affine (h : Directional R) (x : ℤ) (hd : 0 < d) :
    Directional (fun i j => R (x+d*i) (x+d*j)) := by
  refine ⟨h.toLine.pull (s := fun i => x+d*i)
    (fun _ _ he => mul_left_cancel₀ hd.ne' (add_left_cancel he)),?_,?_⟩
  · intro y t ht
    convert h.falling (x+d*y) (d*t) (by positivity) using 1 <;> ring_nf
  · intro y t ht
    convert h.rising (x+d*y) (d*t) (by positivity) using 1 <;> ring_nf

theorem dual (h : Directional R) : Directional (fun x y => R (-y) (-x)) := by
  refine ⟨h.toLine.rev.pull (s := fun x => -x) (fun _ _ he => neg_injective he),?_,?_⟩
  · intro x t ht h₀ h₁
    have hp := h.falling (-(x+2*t)) t ht
    rw [show -(x+2*t)+2*t = -x by omega,show -(x+2*t)+t = -(x+t) by omega] at hp
    exact hp h₁ h₀
  · intro x t ht h₀ h₁ h₂
    have hp := h.rising (-(x+3*t)) t ht
    rw [show -(x+3*t)+3*t = -x by omega, show -(x+3*t)+2*t = -(x+t) by omega,
      show -(x+3*t)+t = -(x+2*t) by omega] at hp
    exact hp h₂ h₁ h₀

theorem stretch (h : Directional R) (hd : 0 < d) (hr : R a (a+d)) : R a (a+3*d) := by
  simpa only [mul_zero,add_zero,mul_comm d 3] using
    Direction.end_dilation ((h.affine a hd).band 56) (by simpa using hr)

theorem stretch_left (h : Directional R) (hd : 0 < d) (hr : R a (a+d)) :
    R (a-2*d) (a+d) := by
  have hh := h.dual.stretch (a := -(a+d)) hd (by simpa using hr)
  change R (-(-(a+d)+3*d)) (-(-(a+d))) at hh
  rwa [show -(-(a+d)+3*d) = a-2*d by omega, neg_neg] at hh

end Directional
end Erdos195

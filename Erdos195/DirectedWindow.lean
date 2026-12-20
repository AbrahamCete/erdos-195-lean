import Erdos195.OneJump

/-!
# Directional orders in a bounded window

All orientation constraints are now imposed only inside [L,H].
The same end-dilation lemma works with explicit padding.
-/

namespace Erdos195
namespace Direction

structure Window (R : RelationZ) (L H : ℤ) : Prop extends Line R where
  falling : ∀ a d : ℤ, L ≤ a → 0 < d → a+2*d ≤ H →
    R (a+2*d) (a+d) → R (a+d) a → False
  rising : ∀ a d : ℤ, L ≤ a → 0 < d → a+3*d ≤ H →
    R a (a+d) → R (a+d) (a+2*d) → R (a+2*d) (a+3*d) → False

namespace Window

open Directional

variable {R : RelationZ} {L H a d : ℤ}

theorem restrict (w : Window R L H) {A B : ℤ} (h₁ : L ≤ A) (h₂ : B ≤ H) :
    Window R A B :=
  ⟨w.toLine,fun x d hx hd hy => w.falling x d (h₁.trans hx) hd (hy.trans h₂),
    fun x d hx hd hy => w.rising x d (h₁.trans hx) hd (hy.trans h₂)⟩

theorem dual (w : Window R L H) : Window (fun x y => R (-y) (-x)) (-H) (-L) := by
  refine ⟨w.toLine.rev.pull (s := fun x => -x) (fun _ _ he => neg_injective he),?_,?_⟩
  · intro x t hx ht hu h₀ h₁
    have hp := w.falling (-(x+2*t)) t (by omega) ht (by omega)
    rw [show -(x+2*t)+2*t = -x by omega,show -(x+2*t)+t = -(x+t) by omega] at hp
    exact hp h₁ h₀
  · intro x t hx ht hu h₀ h₁ h₂
    have hp := w.rising (-(x+3*t)) t (by omega) ht (by omega)
    rw [show -(x+3*t)+3*t = -x by omega, show -(x+3*t)+2*t = -(x+t) by omega,
      show -(x+3*t)+t = -(x+2*t) by omega] at hp
    exact hp h₂ h₁ h₀

theorem affine (w : Window R L H) (x : ℤ) (hd : 0 < d) {A B : ℤ}
    (h₁ : L ≤ x+d*A) (h₂ : x+d*B ≤ H) :
    Window (fun i j => R (x+d*i) (x+d*j)) A B := by
  refine ⟨w.toLine.pull (s := fun i => x+d*i)
    (fun _ _ he => mul_left_cancel₀ hd.ne' (add_left_cancel he)),?_,?_⟩
  · intro y t hy ht hu
    have hl := h₁.trans (add_le_add_right (mul_le_mul_of_nonneg_left hy hd.le) _)
    have hh := (add_le_add_right (mul_le_mul_of_nonneg_left hu hd.le) x).trans h₂
    rw [show x+d*(y+2*t) = x+d*y+2*(d*t) by ring] at hh
    convert w.falling (x+d*y) (d*t) hl (by positivity) hh using 1 <;> ring_nf
  · intro y t hy ht hu
    have hl := h₁.trans (add_le_add_right (mul_le_mul_of_nonneg_left hy hd.le) _)
    have hh := (add_le_add_right (mul_le_mul_of_nonneg_left hu hd.le) x).trans h₂
    rw [show x+d*(y+3*t) = x+d*y+3*(d*t) by ring] at hh
    convert w.rising (x+d*y) (d*t) hl (by positivity) hh using 1 <;> ring_nf

theorem band (w : Window R L H) (n : ℕ) (hl : L ≤ -(n:ℤ)) (hu : (n:ℤ)+3 ≤ H) :
    Band R n := by
  refine ⟨w.toLine,?_,?_⟩
  · intro x y z hz hx hxy he
    have hh := w.falling z (x-y) (by omega) (by omega) (by omega)
    rw [show z+2*(x-y) = x by omega, show z+(x-y) = y by omega] at hh
    exact hh
  · intro x y z r hx hr hxy he hf
    have hh := w.rising x (y-x) (by omega) (by omega) (by omega)
    rw [show x+(y-x) = y by omega, show x+2*(y-x) = z by omega,
      show x+3*(y-x) = r by omega] at hh
    exact hh

theorem either (w : Window R L H) (hl : L ≤ a) (hd : 0 < d) (hu : a+2*d ≤ H) :
    R a (a+d) ∨ R (a+d) (a+2*d) := by
  by_contra hn
  obtain ⟨ha,hb⟩ := not_or.mp hn
  exact w.falling a d hl hd hu ((w.total (by omega : a+d ≠ a+2*d)).resolve_left hb)
    ((w.total (by omega : a ≠ a+d)).resolve_left ha)

theorem stretch (w : Window R L H) (hd : 0 < d)
    (hl : L ≤ a-56*d) (hu : a+59*d ≤ H) (hr : R a (a+d)) : R a (a+3*d) := by
  have hw := w.affine a hd (A := -56) (B := 59)
    (by rw [show a+d*(-56) = a-56*d by ring]; exact hl)
    (by rw [show a+d*59 = a+59*d by ring]; exact hu)
  simpa only [mul_zero,add_zero,mul_comm d 3] using
    end_dilation (hw.band 56 (by decide) (by decide)) (by simpa using hr)

theorem stretch_left (w : Window R L H) (hd : 0 < d)
    (hl : L ≤ a-58*d) (hu : a+57*d ≤ H) (hr : R a (a+d)) : R (a-2*d) (a+d) := by
  have hh := w.dual.stretch (a := -(a+d)) hd (by omega) (by omega) (by simpa using hr)
  change R (-(-(a+d)+3*d)) (-(-(a+d))) at hh
  rwa [show -(-(a+d)+3*d) = a-2*d by omega, neg_neg] at hh

theorem push_three (w : Window R L H) (hd : 0 < d)
    (hl : L ≤ a-64*d) (hu : a+64*d ≤ H) (hj : Jump R a d) : Jump R a (3*d) := by
  refine ⟨w.stretch hd (by omega) (by omega) hj.1,?_⟩
  have hh := w.either (a := a+2*d) (by omega) hd (by omega)
  rw [show a+2*d+d = a+3*d by omega] at hh
  have hf := hh.resolve_left (w.rising a d (by omega) hd (by omega) hj.1 hj.2)
  rw [show a+2*d+2*d = a+3*d+d by omega] at hf
  simpa only [show a+3*d+3*d = a+2*(3*d) by omega] using
    w.stretch hd (by omega) (by omega) hf

theorem middle_three (w : Window R L H) (hd : 0 < d)
    (hl : L ≤ a-64*d) (hu : a+64*d ≤ H) (hj : Jump R a d) :
    Jump R (a-2*d) (3*d) := by
  have h₁ := w.stretch_left hd (by omega) (by omega) hj.1
  have h₂ := w.stretch (a := a+d) hd (by omega) (by omega)
    (by rw [show a+d+d = a+2*d by omega]; exact hj.2)
  unfold Jump
  rw [show a-2*d+3*d = a+d by omega, show a-2*d+2*(3*d) = a+d+3*d by omega]
  exact ⟨h₁,h₂⟩

end Window
end Direction
end Erdos195

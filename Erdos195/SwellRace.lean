import Erdos195.SwellPace
import Erdos195.SwellRead

/-! # A cheap full traversal is approximately linear on regular rows -/

namespace Erdos195.Swell
open Span Finset

structure Sweep (p : Clock) (m : ℤ) : Prop where
  clear : Clear p m
  sample : ∀ J : ℤ, 64 ≤ J → ∃ z, 0 ≤ z ∧ z ≤ rad ∧ ∀ a i : ℤ,
    -1000 ≤ a → a ≤ 1000 → 2048*J+z+a*J-24 ≤ i → i ≤ 2048*J+z+a*J+24 → Regular p m i

def Off (p : Clock) (m i t : ℤ) := early p m i t = ∅

def On (p : Clock) (m i t : ℤ) := early p m i t = row m

/-- Only an aggregate budget is required. Individual classes may
cross much faster than the mean or even be exempt altogether. -/
def Rate (p : Clock) (m l L : ℤ) := ∀ {i k u}, 0 ≤ i → i ≤ k →
  Pure m Q (early p m i u) → Pure m Q (early p m k u) →
  gain p m i k u * L ≤ (k-i+125829120*L)*l

structure Race (p : Clock) (m n t l L : ℤ) : Prop where
  arch : Arch p m n (Regular p m)
  sweep : Sweep p m
  width : m = Q*l
  size : 0 < l
  budget : rad+32 ≤ L
  first : Off p m 0 t
  last : On p m n t
  pace : Rate p m l L
  fast : n ≤ (Q+262144)*L

namespace Race
variable {p : Clock} {m i k n t l L u : ℤ}

theorem pos (w : Race p m n t l L) : 0 < L := by have := w.budget;unfold rad at *;omega

theorem mesh (w : Race p m n t l L) : Mesh m Q := ⟨⟨40,by decide⟩,⟨_,w.width⟩⟩

theorem first_wt (w : Race p m n t l L) : wt (early p m 0 t) = 0 := by
  rw [show early p m 0 t = ∅ from w.first,wt_empty]

theorem last_wt (w : Race p m n t l L) : wt (early p m n t) = m := by
  rw [show early p m n t = row m from w.last,wt_row w.arch.pos.le]

theorem slope (w : Race p m n t l L)
    (hi : 0 ≤ i) (hik : i ≤ k) (h₁ : Pure m Q (early p m i u))
    (h₂ : Pure m Q (early p m k u)) :
    (wt (early p m k u) - wt (early p m i u))*L ≤ (k-i+125829120*L)*l :=
  (mul_le_mul_of_nonneg_right (wt_inc _ _) w.pos.le).trans
    (w.pace hi hik h₁ h₂)

theorem low (w : Race p m n t l L) : (Q-125829120)*L ≤ n := by
  have hf : Pure m Q (early p m 0 t) := by rw [w.first];exact pure_empty _ _
  have hh : Pure m Q (early p m n t) := by rw [w.last];exact pure_full _ _
  have := w.slope le_rfl w.arch.len hf hh
  rw [w.first_wt,w.last_wt,sub_zero,sub_zero,w.width,mul_right_comm] at this
  have := le_of_mul_le_mul_right this w.size
  rw [sub_mul];omega

theorem run (w : Race p m n t l L) (hi : 0 ≤ i) (hi' : i ≤ n) (g : Regular p m i) :
    i*l - 126091264*(L*l) ≤ wt (early p m i t)*L ∧ wt (early p m i t)*L ≤ i*l+125829120*(L*l) := by
  have hf : Pure m Q (early p m 0 t) := by rw [w.first];exact pure_empty _ _
  have hh : Pure m Q (early p m n t) := by rw [w.last];exact pure_full _ _
  have h := g.pure w.mesh le_rfl t
  have h₁ := w.slope le_rfl hi hf h
  have h₂ := w.slope hi hi' h hh
  rw [w.first_wt,sub_zero,sub_zero,add_mul,mul_assoc] at h₁
  rw [w.last_wt,w.width,sub_mul,mul_right_comm,add_mul,sub_mul,mul_assoc 125829120] at h₂
  have hw := mul_le_mul_of_nonneg_right w.fast w.size.le
  rw [mul_assoc, add_mul] at hw
  rw [mul_assoc Q,←w.width] at h₂
  omega

theorem loss (w : Race p m n t l L) (hi : 0 ≤ i) (hik : i ≤ k) (hk : k ≤ n)
    (g : Regular p m i) (h : Regular p m k) :
    gain p m k i t ≤ 3*(unit*l) := by
  have h₁ := (w.run hi (hik.trans hk) g).2
  have h₂ := (w.run (hi.trans hik) hk h).1
  have h₃ := w.pace hi hik
    (g.pure w.mesh le_rfl t) (h.pure w.mesh le_rfl t)
  rw [add_mul,sub_mul,mul_assoc] at h₃
  have hh := congrArg (· * L) (wt_shift (early p m i t) (early p m k t))
  rw [add_mul,add_mul] at hh
  have := mul_pos w.pos w.size
  unfold gain at *
  apply le_of_mul_le_mul_right _ w.pos
  rw [mul_assoc 3,mul_right_comm unit,mul_assoc unit]
  unfold unit;omega

theorem flow (w : Race p m n t l L) (hi : 0 ≤ i) (hik : i ≤ k) (hk : k ≤ n)
    (g : Regular p m i) (h : Regular p m k) (u : ℤ) :
    wt (early p m k u) - wt (early p m i u) -
    (wt (early p m k t) - wt (early p m i t)) ≤ 3*(unit*l) := by
  have h₁ := (w.run hi (hik.trans hk) g).2
  have h₂ := (w.run (hi.trans hik) hk h).1
  have h₃ := w.slope hi hik (g.pure w.mesh le_rfl u) (h.pure w.mesh le_rfl u)
  rw [add_mul,sub_mul (k : ℤ),mul_assoc 125829120,sub_mul] at h₃
  have := mul_pos w.pos w.size
  apply le_of_mul_le_mul_right _ w.pos
  rw [mul_assoc 3,sub_mul,sub_mul,sub_mul (wt (early p m k t)),mul_right_comm unit,mul_assoc unit]
  unfold unit;omega

end Race

end Erdos195.Swell

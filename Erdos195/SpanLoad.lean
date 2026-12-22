import Erdos195.SpanSlope

/-! # The cut that almost attains the uniform slope -/

namespace Erdos195.Span
open Finset

structure Race (p : Clock) (m n t L V S : ℤ) : Prop where
  board : Board p m n
  slope : Slope p m n L V
  pos : 0 < V
  rate : V ≤ L
  width : m = 4096*S
  scale : 1048576*V ≤ S
  first : wt (early p m 0 t) = 0
  last : wt (early p m n t) = m
  fit : n*V ≤ m*L + 3*(V*L)

namespace Race
variable {p : Clock} {m n t L V S i j : ℤ}

theorem len (h : Race p m n t L V S) : 0 < L := lt_of_lt_of_le h.pos h.rate

theorem large (h : Race p m n t L V S) : 0 < S := by have := h.scale;have := h.pos;omega

theorem growth (h : Race p m n t L V S) (hi : 0 ≤ i) (hij : i ≤ j) (hj : j ≤ n)
    (u : ℤ) : (wt (early p m j u) - wt (early p m i u))*L ≤ (j-i)*V+V*L :=
  (mul_le_mul_of_nonneg_right (wt_inc _ _) h.len.le).trans (h.slope _ _ _ hi hij hj)

theorem run (h : Race p m n t L V S) (hi : 0 ≤ i) (hi' : i ≤ n) :
    i*V-4*(V*L) ≤ wt (early p m i t)*L ∧ wt (early p m i t)*L ≤ i*V+V*L := by
  have h₁ := h.growth le_rfl hi hi' t
  have h₂ := h.growth hi hi' le_rfl t
  rw [h.first,sub_zero,sub_zero] at h₁
  rw [h.last,sub_mul,sub_mul] at h₂
  have := h.fit
  omega

theorem spare (h : Race p m n t L V S) (hi : 0 ≤ i) (hij : i ≤ j) (hj : j ≤ n) :
    gain p m i j t + wt (early p m i t) ≤ wt (early p m j t) + 6*V := by
  have := h.run hi (hij.trans hj)
  have := h.run (hi.trans hij) hj
  have hb := h.slope _ _ t hi hij hj
  rw [sub_mul] at hb
  apply le_of_mul_le_mul_right _ h.len
  rw [add_mul,add_mul,mul_assoc]
  omega

theorem loss (h : Race p m n t L V S) (hi : 0 ≤ i) (hij : i ≤ j) (hj : j ≤ n) :
    16*gain p m j i t < S := by
  have hh := h.spare hi hij hj
  have := h.scale
  have := h.pos
  have := wt_shift (early p m i t) (early p m j t)
  unfold gain at *
  omega

theorem flow (h : Race p m n t L V S) (hi : 0 ≤ i) (hij : i ≤ j) (hj : j ≤ n)
    (u : ℤ) : 4*(wt (early p m j u)-wt (early p m i u) -
    (wt (early p m j t)-wt (early p m i t))) < S := by
  have := h.run hi (hij.trans hj)
  have := h.run (hi.trans hij) hj
  have hh := h.growth hi hij hj u
  rw [sub_mul,sub_mul] at hh
  have hp := mul_pos h.pos h.len
  have hb := mul_le_mul_of_nonneg_right h.scale h.len.le
  rw [mul_assoc] at hb
  apply lt_of_mul_lt_mul_right _ h.len.le
  rw [mul_assoc,sub_mul,sub_mul,sub_mul]
  omega

end Race
end Erdos195.Span

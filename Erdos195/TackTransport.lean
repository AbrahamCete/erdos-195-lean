import Erdos195.TackClimb
import Erdos195.SpanSlope

/-! # The single-pair power bound on every board -/

namespace Erdos195.Tack
open Erdos195.Span Finset

private theorem mesh {m e : ℤ} (hm : Dy m) (he : Dy e) (h : e ≤ m) :
    ∃ d, Mesh m d ∧ m = d*e := by
  obtain ⟨i,rfl⟩ := hm
  obtain ⟨j,rfl⟩ := he
  have hji := (pow_le_pow_iff_right₀ (by decide : (1:ℤ) < 2)).mp h
  have he : (2:ℤ)^i = 2^(i-j)*2^j := by rw [←pow_add,Nat.sub_add_cancel hji]
  exact ⟨_,⟨⟨_,rfl⟩,⟨_,he⟩⟩,he⟩

/-- All gained lanes, not merely the increase in count. The row width
is arbitrary and the starting row and cut are unrestricted. -/
theorem transport {p : Clock} {m n : ℤ} (w : Board p m n) (k : ℕ) :
    Bound p m n (U^k) (65*W^k) := by
  intro i j t hi hij hj hu
  have he : Dy (32*W^k) := by
    refine Dy.mul ⟨5,by decide⟩ ⟨18*k,?_⟩
    rw [pow_mul]
    rfl
  by_cases hh : 32*W^k ≤ m
  · obtain ⟨d,hd,hm⟩ := mesh w.width he hh
    have hp : 0 < 32*U^k := mul_pos (by decide) (pow_pos (by decide) _)
    have hc := Pass.count (climb k) hp w hd he hm hi hj hij t
    apply (mul_le_mul_iff_left₀ hp).mp
    exact hc.trans (le_trans (add_le_add_left (mul_le_mul_of_nonneg_right hu he.pos.le) _)
      (by exact le_of_eq (by ring)))
  have ht : gain p m i j t ≤ m :=
    (wt_mono (sdiff_subset.trans (early_sub _ _ _ _))).trans (wt_row w.pos.le).le
  have := he.pos
  omega

end Erdos195.Tack

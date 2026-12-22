import Erdos195.TackCount

/-! # A strictly superlinear lower bound on passage length -/

namespace Erdos195.Tack
open Erdos195.Span

abbrev W : ℤ := 262144
abbrev U : ℤ := 262206

variable {p : Clock} {m n d e P a b t x : ℤ}

theorem first (e : ℤ) : Pass e e := by
  intro p n t w hs hf
  have hh (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ n) : wt (early p e i t) ≤ i := by
    induction i, hi using Int.leInduction with
    | base => exact hs.le
    | succ i hi ih =>
      have := w.unit hi (by omega) t
      have := ih (by omega)
      omega
  exact hf ▸ hh n w.len le_rfl

private theorem rate {g i : ℤ} (he : Dy e) (hP : 0 < P) (hn : 0 ≤ n)
    (hi : 0 ≤ i) (hi' : i ≤ n) (hu : n < U*P)
    (hc : g*P ≤ i*e+(e+e)*P) :
    n*g ≤ i*(W*e)+n*(64*e) := by
  apply (mul_le_mul_iff_left₀ hP).mp
  have hx := mul_le_mul_of_nonneg_right hu.le (mul_nonneg hi he.pos.le)
  have hy := mul_le_mul_of_nonneg_left hi' (mul_nonneg (by omega : 0 ≤ 62*P) he.pos.le)
  calc
    n*g*P = n*(g*P) := mul_assoc _ _ _
    _ ≤ n*(i*e+(e+e)*P) := mul_le_mul_of_nonneg_left hc hn
    _ ≤ (U*P)*(i*e)+n*((e+e)*P) := by rw [mul_add];exact add_le_add_left hx _
    _ = ((W*P)*(i*e)+n*((e+e)*P)) + (62*P*e)*i := by unfold W U; ring
    _ ≤ ((W*P)*(i*e)+n*((e+e)*P)) + (62*P*e)*n := add_le_add_right hy _
    _ = (i*(W*e)+n*(64*e))*P := by ring

/-- All thresholds inherit the inductive bound. A passage that runs
too fast would therefore have the impossible nearly linear profile. -/
theorem Pass.climb (h : Pass e P) (he : Dy e) (hw : 32 ≤ e) (hP : 0 < P) :
    Pass (W*e) (U*P) := by
  intro p n t w hs hf
  have hd : Mesh (W*e) W := ⟨⟨18,by decide⟩,dvd_mul_right _ _⟩
  have hn := first _ w hs hf
  by_contra! h'
  apply Pace.impossible (p := p) (m := W*e) (n := n) (s := 64*e) (t := t)
  refine ⟨w,by unfold W;omega,by omega,hn,hs,hf,?_⟩
  intro i j u hi hij hj
  exact rate he hP w.len (by omega) (by omega) h' (h.count hP w hd he rfl hi hj hij u)

theorem climb (k : ℕ) : Pass (32*W^k) (32*U^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; exact first _
  | succ k ih =>
    rw [pow_succ',pow_succ',mul_left_comm (32:ℤ) W,mul_left_comm (32:ℤ) U]
    have he : Dy (32*W^k) := by
      refine Dy.mul ⟨5,by decide⟩ ⟨18*k,?_⟩
      rw [pow_mul]
      rfl
    have hh : 1 ≤ W^k := pow_pos (by decide : 0 < W) k
    intro p n t w hs hf
    exact ih.climb he (by omega) (mul_pos (by decide) (pow_pos (by decide) _)) w hs hf

end Erdos195.Tack

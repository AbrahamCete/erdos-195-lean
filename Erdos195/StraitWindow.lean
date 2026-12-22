import Erdos195.StraitInterpolate

/-! # Many rough meshes in a dyadic window -/

namespace Erdos195.Strait
open Finset

def window (P : Finset ℕ) (D : ℕ) := (Ioc D (2*D)).filter (clean P)

variable {P : Finset ℕ} {D j b : ℕ}

theorem split (P : Finset ℕ) (D : ℕ) :
    #(sift P (2*D)) = #(sift P D) + #(window P D) := by
  have g : sift P (2*D) = sift P D ∪ window P D := by
    ext i
    simp only [sift,window,mem_filter,mem_union,mem_Icc,mem_Ioc]
    by_cases h : clean P i <;> simp [h]
    omega
  rw [g,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro i hi h
  have a := (mem_Icc.mp (mem_filter.mp hi).1).2
  have y := (mem_Ioc.mp (mem_filter.mp h).1).1
  omega

private theorem remainder (h : Table P (2^j)) (hj : 0 < j) (hD : (2*(2^j))^b ≤ D) :
    (2:ℝ)^b * ((D:ℝ)*rate P - #(window P D)) ≤ 320*D*((j:ℝ)+1)^2 := by
  have u := h.interpolate D b
  have v := h.interpolate (2*D) b
  have g : D*rate P - (#(window P D):ℝ) = err P D - err P (2*D) := by
    unfold err
    rw [split]
    push_cast;ring
  have hh : (2*(↑((2:ℕ)^j):ℝ))^b ≤ D := by exact_mod_cast hD
  have hl : load P ≤ 8*((j:ℝ)+1) := by linarith only [h.load_bound hj]
  have h₀ : load P^2 ≤ (8*((j:ℝ)+1))^2 := by have := load_pos P;gcongr
  rw [g]
  push_cast at hh u v
  have ha := mul_le_mul_of_nonneg_left (le_abs_self (err P D)) (by positivity : 0 ≤ (2:ℝ)^b)
  have hc := mul_le_mul_of_nonneg_left (neg_le_abs (err P (2*D))) (by positivity : 0 ≤ (2:ℝ)^b)
  linarith only [u,v,ha,hc,mul_le_mul_of_nonneg_right hh (sq_nonneg (load P)),
    mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α := ℝ) D)]

theorem Table.thick (h : Table P (2^j)) (hj : 0 < j)
    (hb : 10240*(j+1)^3 ≤ 2^b) (hD : (2*(2^j))^b ≤ D) :
    D ≤ 32*(j+1)*#(window P D) := by
  have hu : 10240*((j:ℝ)+1)^3 ≤ 2^b := by exact_mod_cast hb
  have hv := h.survival hj
  have v := remainder h hj hD
  have r : (D:ℝ) ≤ 32*((j:ℝ)+1)*#(window P D) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^b)
    linarith only [mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ (j:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) D),
      mul_le_mul_of_nonneg_left hv (show 0 ≤ (2:ℝ)^b*D by positivity)]
  exact_mod_cast r

end Erdos195.Strait

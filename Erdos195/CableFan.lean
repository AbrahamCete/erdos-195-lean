import Erdos195.CableWeight

/-! # Uniform multiplicity of a contracting affine tail -/

namespace Erdos195.Cable
open Finset

/-- Forward dilation with an error bounded relative to its departure from 1. -/
def Link (u : ℝ) (Q n y : ℕ) :=
  u*n ≤ y ∧ (y:ℝ)+Q ≤ u*(n+Q)

/-- The offset does not accumulate with the number of steps. -/
def Reach (u : ℝ) (Q n y : ℕ) :=
  ∃ j : ℕ, u^j*n ≤ y ∧ (y:ℝ)+Q ≤ u^j*(n+Q)

variable {u : ℝ} {Q n y z a b D : ℕ}

theorem Link.reach (g : Link u Q n y) : Reach u Q n y :=
  ⟨1,by simpa using g.1,by simpa using g.2⟩

theorem Reach.step (g : Reach u Q n y) (h : Link u Q y z) (p : 0 ≤ u) :
    Reach u Q n z := by
  obtain ⟨i,l,r⟩ := g
  refine ⟨i+1,?_,?_⟩
  · rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left l p).trans h.1
  rw [pow_succ',mul_assoc]
  exact h.2.trans (mul_le_mul_of_nonneg_left r p)

/-- In an interval of aspect ratio 4/3 the power is determined by the
starting point, once it is sufficiently large relative to the error. -/
theorem exponent (p : 3/2 ≤ u) (big : 8*Q ≤ n) (l : 3*D ≤ y) (r : z < 4*D)
    (w : (y:ℝ)+Q ≤ u^a*(n+Q)) (v : u^b*n ≤ z) : b ≤ a := by
  by_contra! h
  have up : 0 < u := by linarith
  have e : u^(a+1)*n ≤ (z:ℝ) :=
    le_trans (by gcongr <;> first | omega | linarith) v
  rw [pow_succ,mul_right_comm] at e
  have j := mul_le_mul_of_nonneg_left p (show 0 ≤ u^a*n by positivity)
  have f := mul_le_mul_of_nonneg_left (show 8*(Q:ℝ) ≤ n by exact_mod_cast big)
    (show 0 ≤ u^a by positivity)
  have k : 3*(D:ℝ) ≤ y := by exact_mod_cast l
  have s : (z:ℝ) < 4*D := by exact_mod_cast r
  linarith only [e,j,f,k,s,w,Nat.cast_nonneg (α := ℝ) Q]

theorem diameter (p : 3/2 ≤ u) (big : 8*Q ≤ n)
    (y1 : 3*D ≤ y) (y2 : y < 4*D) (z1 : 3*D ≤ z) (z2 : z < 4*D)
    (w : Reach u Q n y) (v : Reach u Q n z) :
    n*(z-y) ≤ 4*D*Q := by
  obtain ⟨a,l,r⟩ := w
  obtain ⟨b,h,e⟩ := v
  have eq := Nat.le_antisymm (exponent p big z1 y2 e l) (exponent p big y1 z2 r h)
  subst b
  by_cases q : y ≤ z
  · have f := mul_le_mul_of_nonneg_right l (show 0 ≤ (Q:ℝ) by positivity)
    have g := mul_le_mul_of_nonneg_left e (show 0 ≤ (n:ℝ) by positivity)
    have i := mul_le_mul_of_nonneg_left l (show 0 ≤ (n:ℝ) by positivity)
    have b := mul_le_mul_of_nonneg_right (show (y:ℝ) ≤ 4*D by exact_mod_cast y2.le)
      (show 0 ≤ (Q:ℝ) by positivity)
    have result : (n:ℝ)*(z-y) ≤ 4*D*Q := by
      linarith only [f,g,i,b,show 0 ≤ (n:ℝ)*Q by positivity]
    rw [←Nat.cast_sub q] at result
    exact_mod_cast result
  simp [Nat.sub_eq_zero_of_le (by omega : z ≤ y)]

end Erdos195.Cable

import Erdos195.CoveReach

/-! # Aim the short pair at one odd multiple of the original step -/

namespace Erdos195.Cove
open Erdos195.Gale Finset

variable {p : Ranking} {T : ℕ} {l r a b d m : ℤ}

private theorem slot (hd : 0 < d) (hu : b ≤ m*d) (hb : d ≤ 4*b) (hm : m%2=0) :
    ∃ i : ℤ, 0 < i ∧ i < m ∧ i%2=1 ∧ -(3*d) ≤ 4*(b-i*d) ∧ 4*(b-i*d) ≤ 5*d := by
  let j := (4*b-d)/(8*d)
  have hj : 0 ≤ j := Int.ediv_nonneg (by omega) (by omega)
  have ht := Int.emod_nonneg (4*b-d) (by omega : 8*d ≠ 0)
  have h₀ : j*(8*d) ≤ 4*b-d := by
    have := Int.emod_add_mul_ediv (4*b-d) (8*d)
    rw [mul_comm (8*d)] at this
    unfold j;omega
  have h₁ : 4*b-d < (j+1)*(8*d) :=
    (Int.ediv_lt_iff_lt_mul (by omega : 0 < 8*d)).mp (show j < j+1 by omega)
  have h₂ : (2*j)*d < m*d := by linarith
  have h₃ : 2*j < m := lt_of_mul_lt_mul_right h₂ hd.le
  exact ⟨2*j+1,by omega,by omega,by omega,by linarith,by linarith⟩

private theorem target (w : Field p T l r)
    (hd : 32 ≤ d) (hl : l+32*d ≤ 0) (hr : m*d+32*d ≤ r)
    (hm : 2 ≤ m) (mo : m%2=0) (ha : 0 ≤ a) (ab : a < b) (hb : b ≤ m*d)
    (hu : b-a ≤ 16) (ao : a%2=0) (bo : b%2=0)
    (ea : paint p T a = paint p T 0) (eb : paint p T b = paint p T 0) :
    ∃ i z : ℤ, 0 < i ∧ i < m ∧ i%2=1 ∧ z%2=0 ∧ paint p T z = paint p T 0 ∧
      4*|z-i*d| ≤ 3*d := by
  by_cases e : 4*b < d
  · obtain ⟨z,hz,ez,u,v,o⟩ := reach w (x := a) (y := b) (d := d)
      (by omega) (by omega) ab.ne (by rw [abs_of_pos (by omega : 0 < b-a)];omega)
      (by omega) (eb.trans ea.symm)
    have h := o.mp ab
    rw [abs_of_pos (by omega : 0 < z-a)] at u v
    refine ⟨1,z,by decide,by omega,by decide,by omega,ez.trans ea,?_⟩
    rw [one_mul]
    rcases le_total z d with g|g
    · rw [abs_of_nonpos (by omega : z-d ≤ 0)];omega
    · rw [abs_of_nonneg (by omega : 0 ≤ z-d)];omega
  obtain ⟨i,hi,hu',oi,lo,up⟩ := slot (by omega) hb (by omega) mo
  by_cases he : 4*(b-i*d) ≤ 3*d
  · refine ⟨i,b,hi,hu',oi,bo,eb,?_⟩
    rcases le_total b (i*d) with g|g
    · rw [abs_of_nonpos (by omega : b-i*d ≤ 0)];omega
    · rw [abs_of_nonneg (by omega : 0 ≤ b-i*d)];omega
  obtain ⟨z,hz,ez,u,v,o⟩ := reach w (x := b) (y := a) (d := d)
    (by omega) (by omega) ab.ne' (by rw [abs_of_neg (by omega : a-b < 0)];omega)
    (by omega) (ea.trans eb.symm)
  have h : z ≤ b := by omega
  rw [abs_of_nonpos (by omega : z-b ≤ 0)] at u v
  refine ⟨i,z,hi,hu',oi,by omega,ez.trans eb,?_⟩
  rcases le_total z (i*d) with g|g
  · rw [abs_of_nonpos (by omega : z-i*d ≤ 0)];omega
  · rw [abs_of_nonneg (by omega : 0 ≤ z-i*d)];omega

theorem aim (w : Field p T l r) (hd : 32 ≤ d) (ho : d%2=1)
    (hl : l+32*d ≤ 0) (hr : m*d+32*d ≤ r) (u : Return p T 0 d m) :
    ∃ i z : ℤ, 0 < i ∧ i < m ∧ i%2=1 ∧ z%2=0 ∧ paint p T z = paint p T 0 ∧
      4*|z-i*d| ≤ 3*d := by
  obtain ⟨a,b,ha,ab,hb,hu,ao,bo,ea,eb⟩ := close_pair w
    (by omega) (show m*d ≤ r by omega) (by omega) ho u
  exact target w hd hl hr u.1 u.2.2.1 ha ab hb hu ao bo ea eb

end Erdos195.Cove

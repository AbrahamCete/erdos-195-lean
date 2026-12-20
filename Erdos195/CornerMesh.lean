import Erdos195.CornerExcess

/-!
# Every residue in every admissible mesh forces a final-wing triple
-/

namespace Erdos195.Corner.Stage

open Direction

variable {R : RelationZ} {t l r n q i : ℤ}

private theorem align (hq : 0 < q) (hi : 0 ≤ i) (hi' : i < q)
    (ht : t ≤ i+q*n) (ht' : i+q*n < t+q)
    (hl : 10*q ≤ l) (hr : 10*q ≤ r) :
    (∀ x : ℤ, -n-9 ≤ x → x < 2*n+9 → -t-l ≤ i+q*x ∧ i+q*x < 2*t+r) ∧
    (∀ x : ℤ, 0 ≤ x → x < n → 0 ≤ i+q*x ∧ i+q*x < t) ∧
    (∀ x : ℤ, x < 0 → i+q*x < 0) ∧ (∀ x : ℤ, n ≤ x → t ≤ i+q*x) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx hu
    have := mul_le_mul_of_nonneg_left (show x ≤ 2*n+8 by omega) hq.le
    rw [show q*(2*n+8) = 2*(q*n)+8*q by ring] at this
    have he := mul_le_mul_of_nonneg_left hx hq.le
    rw [show q*(-n-9) = -(q*n)-9*q by ring] at he
    omega
  · intro x hx hu
    have := mul_nonneg hq.le hx
    have he := mul_le_mul_of_nonneg_left (show x ≤ n-1 by omega) hq.le
    rw [mul_sub,mul_one] at he
    omega
  · intro x hx
    have he := mul_le_mul_of_nonneg_left (show x ≤ -1 by omega) hq.le
    rw [mul_neg,mul_one] at he
    omega
  · intro x hx
    have := mul_le_mul_of_nonneg_left hx hq.le
    omega

/-- Rounding the first block away from the boundary costs one more
position of excess at most. -/
theorem mesh (h : Stage R t l r) (hq : 0 < q) (hi : 0 ≤ i) (hi' : i < q)
    (ht : t ≤ i+q*n) (ht' : i+q*n < t+q) (hn : 0 ≤ n)
    (hl : 10*q ≤ l) (hr : 10*q ≤ r) :
    Stage (fun a b => R (i+q*a) (i+q*b)) n 9 9 := by
  obtain ⟨box,main,back,last⟩ := align hq hi hi' ht ht' hl hr
  refine ⟨h.toLine.pull (s := fun a => i+q*a)
    (fun _ _ he => mul_left_cancel₀ hq.ne' (add_left_cancel he)),?_,?_,?_⟩
  · intro a b ha ha' hb hb'
    exact h.first _ _ (main a ha ha').1 (main a ha ha').2 (box b hb (by omega)).1 (back b hb')
  · intro a b ha ha' hb hb'
    exact h.next _ _ (box a ha (by omega)).1 (back a ha') (last b hb) (box b (by omega) hb').2
  · intro a b c d ha ha' hd hd' ec ed
    exact h.free (i+q*a) (i+q*b) (i+q*c) (i+q*d)
      (box a ha ha').1 (box a ha ha').2 (box d hd hd').1 (box d hd hd').2
      (by rw [ec]; ring) (by rw [ed]; ring)

/-- Find a triple at a positive integer multiple of q in the requested
class. The quotient of the step is controlled by the normalized size. -/
theorem spray (h : Stage R t l r) (hq : 0 < q) (hi : 0 ≤ i) (hi' : i < q)
    (ht : 1000*buffer*q ≤ t) (hl : 10*q ≤ l) (hr : 10*q ≤ r) :
    ∃ a d : ℤ, Inward R t r a (q*d) ∧ a%q = i ∧ 0 < d ∧ 2*d ≤ t/q+9 := by
  let n := (t-1-i)/q+1
  have hn : t ≤ i+q*n ∧ i+q*n < t+q := by
    have h₀ := Int.ediv_mul_le (t-1-i) hq.ne'
    have h₁ := (Int.ediv_lt_iff_lt_mul hq).mp (show (t-1-i)/q < n by unfold n; omega)
    rw [mul_comm _ q] at h₀ h₁
    unfold n at *; rw [mul_add,mul_one] at h₁ ⊢
    omega
  have hh := buffer_large
  have hn' : 1000*buffer ≤ n := by
    by_contra! hne
    have he := mul_le_mul_of_nonneg_left (show n+1 ≤ 1000*buffer by omega) hq.le
    rw [mul_add,mul_one,mul_comm q (1000*buffer)] at he
    omega
  have he : excess n ≤ 9 := by unfold excess; omega
  have hm := h.mesh hq hi hi' hn.1 hn.2 (by omega) hl hr
  obtain ⟨x,d,hx,hd,hu,ha,hb⟩ := hm.sharp_upper hn' he he
  obtain ⟨box,_,_,last⟩ := align hq hi hi' hn.1 hn.2 hl hr
  have hv := (box (x+2*d) (by omega) (by omega)).2
  have ht' : n-1 ≤ t/q := (Int.le_ediv_iff_mul_le hq).mpr
    (by rw [sub_mul,one_mul,mul_comm n q]; omega)
  refine ⟨i+q*x,d,⟨last x hx,mul_pos hq hd,?_,?_,?_⟩,?_,hd,by omega⟩
  · rwa [show i+q*x+2*(q*d) = i+q*(x+2*d) by ring]
  · rwa [show i+q*x+2*(q*d) = i+q*(x+2*d) by ring,show i+q*x+q*d = i+q*(x+d) by ring]
  · rwa [show i+q*x+q*d = i+q*(x+d) by ring]
  · rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt hi hi']

end Erdos195.Corner.Stage

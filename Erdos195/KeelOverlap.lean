import Erdos195.KeelCone

/-! # Opposing powers must overlap at a finite level -/

namespace Erdos195.Keel

variable {a b c d K A B C : ℕ}

theorem stretch (h : a < b) (ha : 0 < a) (K : ℕ) :
    ∃ n : ℕ, 0 < n ∧ K*a^n < b^n := by
  have est (n : ℕ) : (a+n)*a^n ≤ a*b^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ,←mul_assoc a (b^n)]
      calc
        _ ≤ (a+n)*a^n*(a+1) := by
          have := Nat.mul_le_mul_right (a^n) (show a ≤ a+n by omega)
          linarith only [this]
        _ ≤ _ := Nat.mul_le_mul ih h
  refine ⟨K*a+1,by omega,?_⟩
  apply lt_of_mul_lt_mul_left' (a := a)
  refine lt_of_lt_of_le ?_ (est (K*a+1))
  rw [←mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by rw [mul_comm a];omega) (by positivity)

theorem overlap (h : Cone K A B C) (hc : 0 < c) (hd : c < d) (hu : d ≤ 2*c) :
    ∃ m : ℕ, 0 < m ∧ Forces K (c^m) (d^m) := by
  have ha := h.pos
  have hb := h.left
  have hb' : 0 < B := by omega
  have hd' : 0 < d := by omega
  obtain ⟨n,hn,hs⟩ := stretch h.span hb' 2
  have some : ∃ m : ℕ, B^n*c^m ≤ A^n*d^m := by
    obtain ⟨m,_,hm⟩ := stretch hd hc (B^n)
    exact ⟨m,hm.le.trans (Nat.le_mul_of_pos_left _ (by positivity))⟩
  let m := Nat.find some
  have lo : B^n*c^m ≤ A^n*d^m := Nat.find_spec some
  have hm : 0 < m := by
    by_contra! e
    have e' : m=0 := by omega
    rw [e',pow_zero,pow_zero,mul_one,mul_one] at lo
    exact (not_lt_of_ge lo) (Nat.pow_lt_pow_left hb hn.ne')
  have hf : A^n*d^(m-1) < B^n*c^(m-1) :=
    Nat.lt_of_not_ge (Nat.find_min some (show m-1<m by omega))
  refine ⟨m,hm,h.product (by positivity) (by positivity) hn lo ?_⟩
  rw [show m=m-1+1 by omega,pow_succ,pow_succ,←mul_assoc]
  calc
    _ ≤ B^n*c^(m-1)*(2*c) := Nat.mul_le_mul hf.le hu
    _ = 2*B^n*(c^(m-1)*c) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hs.le

end Erdos195.Keel

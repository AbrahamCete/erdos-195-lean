import Erdos195.KeelProduct

/-! # A cone of slopes forces all of its multiplicative powers -/

namespace Erdos195.Keel

structure Cone (K A B C : ℕ) : Prop where
  pos : 0 < A
  left : A < B
  span : B < C
  right : C < 2*A
  margin : K*(2*A-B) < A

variable {K A B C a b n : ℕ}

theorem Cone.inside (h : Cone K A B C) (ha : 0 < a)
    (lo : B*a ≤ A*b) (hi : A*b ≤ C*a) : Near K a b := by
  have x := Nat.mul_lt_mul_of_pos_right h.left ha
  have y := Nat.mul_lt_mul_of_pos_right h.right ha
  have hl := lt_of_lt_of_le x lo
  have hu := lt_of_le_of_lt hi y
  rw [mul_comm 2 A,mul_assoc] at hu
  refine ⟨lt_of_mul_lt_mul_left' hl,lt_of_mul_lt_mul_left' hu,?_⟩
  apply lt_of_mul_lt_mul_left' (a := A)
  calc
    _ = K*(2*A*a-A*b) := by
      rw [mul_left_comm A K, Nat.mul_sub,←mul_assoc,mul_comm A 2]
    _ ≤ K*(2*A*a-B*a) := by gcongr
    _ = K*(2*A-B)*a := by rw [mul_assoc K,Nat.sub_mul]
    _ < _ := Nat.mul_lt_mul_of_pos_right h.margin ha

theorem Cone.product (h : Cone K A B C) (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (lo : B^n*a ≤ A^n*b) (hi : A^n*b ≤ C^n*a) : Forces K a b := by
  have x := h.pos
  have y := h.left
  have z := h.span
  have hy : 0 < B := by omega
  have hz : 0 < C := by omega
  induction n,hn using Nat.le_induction generalizing a b with
  | base =>
    rw [pow_one,pow_one] at lo hi
    exact (h.inside ha lo hi).forces
  | succ n _ ih =>
    rw [pow_succ,pow_succ] at lo hi
    by_cases q : A^n*A*b ≤ C^n*B*a
    · have f := (h.inside (a := a*A) (b := a*B) (by positivity)
        (by exact le_of_eq (by ring)) (by
          rw [show A*(a*B)=B*(a*A) by ring];gcongr)).forces
      refine Forces.reduce (t := A) (f.trans (ih (by positivity) (by positivity) ?_ ?_)) x
      · linarith only [lo]
      · linarith only [q]
    have w := (h.inside (a := a*C^n) (b := b*A^n) (by positivity)
      (by linarith only [q]) (by linarith only [hi])).forces
    refine Forces.reduce (t := C^n) (w.trans (ih (by positivity) (by positivity) ?_ ?_))
      (by positivity)
    · rw [show B^n*(b*A^n)=A^n*(b*B^n) by ring];gcongr
    · exact le_of_eq (by ring)

end Erdos195.Keel

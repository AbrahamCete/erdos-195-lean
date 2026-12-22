import Erdos195.MastRung

/-! # A common dropping rung turns small lateral moves into forward comparisons -/

namespace Erdos195.Mast
open Erdos195.Keel

variable {j g K A B C m n W T l t v i D : ℕ} {u : Bool} {r : ℕ → ℕ → Prop}

theorem Panel.size (s : Panel j g u K A B C m n W T l) (i : ℕ) :
    0 < A^l ∧ A^l ≤ rung g m i*B^l :=
  ⟨s.compare.1,s.compare.2.trans (Nat.le_mul_of_pos_left _ (rung.pos s.path m i))⟩

theorem Panel.below (s : Panel j g false K A B C m n W T l) (ht : T ≤ t) (i : ℕ) :
    Arc j false K (mark g A B l m i t j) (mark g A B l m i t (j+1)) := by
  obtain ⟨p,h⟩ := s.size i
  have jp := s.leg
  have kp := s.near
  have z := s.move ht i
  have e : (j+1)*mark g A B l m i t j = j*mark g A B l m i t (j+1)+A^l := by
    unfold mark;ring
  simp only [Arc,Bool.false_eq_true,↓reduceIte,e,Nat.add_sub_cancel_left]
  refine ⟨by unfold mark;omega,by omega,?_⟩
  have b := Nat.mul_lt_mul_of_pos_left (show K<t by omega) p
  have c := Nat.mul_le_mul_right t h
  have d := Nat.le_mul_of_pos_left (rung g m i*(B^l*t)) jp
  rw [mul_assoc] at c
  rw [mul_comm K]
  unfold mark
  omega

theorem Panel.above (s : Panel j g true K A B C m n W T l) (ht : T ≤ t) (hv : v ≤ T+W)
    (lt : t < v) (i : ℕ) :
    Arc j true K (mark g A B l m i t j) (mark g A B l m i v (j+1)) := by
  let V := rung g m i*B^l
  let L := j*(j+1)
  have f := s.size i
  have hV : A^l ≤ V := f.2
  have vp := f.1.trans_le hV
  have jp := s.leg
  have hl : 2 ≤ L := (show 2≤j+1 by omega).trans (Nat.le_mul_of_pos_left _ jp)
  have low := Nat.mul_le_mul_right V hl
  have dn := Nat.mul_le_mul_left (L*V) (show t+1 ≤ v by omega)
  have up := Nat.mul_le_mul_left (L*V) (show v ≤ t+W by omega)
  let a := mark g A B l m i t j
  let b := mark g A B l m i v (j+1)
  have e : (j+1)*a+L*V*v=j*b+L*V*t+A^l := by unfold a b mark L V;ring
  have p := f.1
  have k : V*t ≤ a := by
    unfold a mark V
    rw [mul_assoc]
    exact (Nat.le_mul_of_pos_left _ jp).trans (Nat.le_add_left _ _)
  have kp := s.near
  simp only [Arc,↓reduceIte]
  change 0 < a ∧ (j+1)*a < j*b ∧ K*(j*b-(j+1)*a) < a
  refine ⟨by unfold a mark;omega,?_,?_⟩
  · rw [mul_add,mul_one] at dn
    omega
  · rw [mul_add] at up
    calc
      _ ≤ K*(L*V*W) := Nat.mul_le_mul_left _ (by omega)
      _ = V*(K*L*W) := by ring
      _ < V*T := Nat.mul_lt_mul_of_pos_left (by unfold L;omega) vp
      _ ≤ _ := (Nat.mul_le_mul_left V ht).trans k

theorem Scene.carry (s : Scene j g true K A B C m n W T l D r) (ht : T ≤ t)
    (hv : v ≤ T+W) (lt : t < v) (hi : i < m)
    (drop : r (mark g A B l m i v (j+1)*D) (mark g A B l m i v j*D)) :
    r (mark g A B l m i t j*D) (mark g A B l m i v j*D) := by
  have := s.panel.pair
  have := s.panel.path
  exact s.order.trans (s.covers.zoom s.pos (s.panel.above ht hv lt i)
    (Nat.mul_le_mul_right _ (s.panel.sizes hi.le (ht.trans lt.le) hv
      (Nat.succ_pos j) (by omega)).2)) drop

end Erdos195.Mast

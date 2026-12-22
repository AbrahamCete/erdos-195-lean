import Erdos195.SparFork

/-! # One common subgrid at every requested height -/

namespace Erdos195.Spar
open Erdos195.Keel Erdos195.Mast Erdos195.Boom

variable {K M H A B C x y D : ℕ} {r : ℕ → ℕ → Prop}

theorem Wide.zoom (h : Wide K x y) (hd : 0 < D) : Wide K (x*D) (y*D) := by
  obtain ⟨p,e,w⟩ := h
  refine ⟨Nat.mul_pos p hd,?_,?_⟩
  · rw [←mul_assoc];exact Nat.mul_lt_mul_of_pos_right e hd
  rw [←mul_assoc,←Nat.sub_mul,←mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right w hd

theorem Wide.mono (h : Wide M x y) (e : K ≤ M) : Wide K x y :=
  ⟨h.1,h.2.1,lt_of_le_of_lt (by gcongr) h.2.2⟩

theorem Safe.zoom (s : Safe K H r) (hd : 0 < D) {V} (bound : V*D ≤ H)
    (le : K ≤ M) : Safe M V (scale r D) := by
  intro x y g h
  have v := s ((g.mono le).zoom hd) ((Nat.mul_le_mul_right _ h).trans bound)
  exact v

theorem Safe.band (s : Safe K H r) (hb : 3*A < B)
    (hk : K*(C-3*A) < A) : Band A B C H (fun x y => r x y) := by
  intro x y p l h b
  have lt := (Nat.mul_lt_mul_of_pos_right hb p).trans_le l
  rw [mul_comm 3 A,mul_assoc] at lt
  refine s ⟨p,lt_of_mul_lt_mul_left' lt,?_⟩ b
  apply lt_of_mul_lt_mul_left' (a := A)
  calc
    _ = K*(A*y-3*A*x) := by
      rw [mul_left_comm A K,Nat.mul_sub,←mul_assoc,mul_comm A 3]
    _ ≤ K*(C*x-3*A*x) := by gcongr
    _ = K*(C-3*A)*x := by rw [mul_assoc K,Nat.sub_mul]
    _ < _ := Nat.mul_lt_mul_of_pos_right hk p

/-- R depends only on the aperture, and not on the eventual height of the grid. -/
theorem radial (K : ℕ) :
    ∃ R : ℕ, K < R ∧ ∀ H : ℕ, ∃ D : ℕ, 0 < D ∧
      ∀ {r : ℕ → ℕ → Prop}, Track r → Safe K (H*D) r → Sorted R H (scale r D) := by
  let A := 4*K+2
  let B := 12*K+7
  let C := 12*K+9
  obtain ⟨n,f⟩ := reach (show 0<A by unfold A;omega)
    (show A<B by unfold A B;omega) (show B<C by unfold B C;omega)
  refine ⟨K+1+B^n,by omega,?_⟩
  intro H
  obtain ⟨D,p,b⟩ := f.tail H
  refine ⟨D,p,?_⟩
  intro r h s x y u l v
  have g : Band A B C (H*D) (fun x y => r x y) :=
    s.band (by unfold A B;omega) (by
      rw [show C-3*A=3 by unfold A C;omega];unfold A;omega)
  have e := b h g u ((Nat.mul_le_mul_right x (show B^n ≤ K+1+B^n by omega)).trans l) v
  exact e

theorem Sorted.zoom (s : Sorted K H r) (hd : 0 < D) {V} (bound : V*D ≤ H)
    (le : K ≤ M) : Sorted M V (scale r D) := by
  intro x y p g h
  have v := s (Nat.mul_pos p hd) (y := y*D)
    (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ le).trans g))
    ((Nat.mul_le_mul_right _ h).trans bound)
  exact v

end Erdos195.Spar

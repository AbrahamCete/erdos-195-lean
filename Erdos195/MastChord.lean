import Erdos195.MastPower

/-! # A rational ladder fitting strictly inside a power cone -/

namespace Erdos195.Mast
open Erdos195.Keel

variable {j g K A B C m n : ℕ} {u : Bool}

def Chord (g A B C n m : ℕ) :=
  B^n*g^m < A^n*(g+1)^m ∧ A^n*(g+1)^m ≤ C^n*g^m

theorem Sector.chord (s : Sector j u K A B C) (hg : 0 < g) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ Chord g A B C n m := by
  have ha := s.pos
  have hb := s.lo
  obtain ⟨n,hn,hs⟩ := stretch s.span (by omega) 2
  have some : ∃ m : ℕ, (B+1)^n*g^m ≤ A^n*(g+1)^m := by
    obtain ⟨m,_,hm⟩ := stretch (show g < g+1 by omega) hg ((B+1)^n)
    exact ⟨m,hm.le.trans (Nat.le_mul_of_pos_left _ (by positivity))⟩
  let m := Nat.find some
  have lo : (B+1)^n*g^m ≤ A^n*(g+1)^m := Nat.find_spec some
  have hm : 0 < m := by
    by_contra! e
    rw [show m=0 by omega,pow_zero,pow_zero,mul_one,mul_one] at lo
    exact (not_lt_of_ge lo) (Nat.pow_lt_pow_left (by omega) hn.ne')
  have hf : A^n*(g+1)^(m-1) < (B+1)^n*g^(m-1) :=
    Nat.lt_of_not_ge (Nat.find_min some (show m-1<m by omega))
  refine ⟨n,m,hn,hm,lt_of_lt_of_le ?_ lo,?_⟩
  · exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by omega) hn.ne') (by positivity)
  rw [show m=m-1+1 by omega,pow_succ,pow_succ,←mul_assoc]
  calc
    _ ≤ (B+1)^n*g^(m-1)*(2*g) := Nat.mul_le_mul hf.le (by omega)
    _ = 2*(B+1)^n*(g^(m-1)*g) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hs.le

/-- Each rung multiplies the step by (g+1)/g. -/
def rung (g m i : ℕ) := g^(m-i)*(g+1)^i

theorem rung.pos (hg : 0 < g) (m i : ℕ) : 0 < rung g m i := by unfold rung;positivity

theorem rung.up {i} (hi : i < m) : g*rung g m (i+1) = (g+1)*rung g m i := by
  unfold rung
  rw [show m-i=m-(i+1)+1 by omega,pow_succ,pow_succ]
  ring

theorem rung.cap {i} (hg : 0 < g) (hi : i ≤ m) : rung g m i ≤ g^m*(g+1)^m := by
  unfold rung;gcongr;omega

end Erdos195.Mast

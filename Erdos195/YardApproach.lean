import Erdos195.YardDrift

/-! # Small normalized jumps can reach any prescribed interval -/

namespace Erdos195.Yard
open Erdos195.Helm Erdos195.Spar Erdos195.RayMerge

variable {M t s X Q : ℕ} {P : ℕ → Prop}

/-- At each jump the normalized point moves by more than zero and at
least 1/(3Q), but less than 1/Q. It may take arbitrarily many ordinary
ternary levels to obtain a jump. -/
theorem Drift.seek (f : Drift M P) (h : M ≤ s) (v : P s)
    (q : 3 ≤ Q) (l : s ≤ X) (j : ℕ) :
    ∃ n t : ℕ, P t ∧ M*3^n ≤ t ∧ Q*t < (Q*X+1)*3^n ∧
      (X*3^n ≤ t ∨ j*3^n ≤ 3*Q*t) := by
  induction j with
  | zero =>
    refine ⟨0,s,v,by simpa,?_,Or.inr (by simp)⟩
    rw [pow_zero,mul_one]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ l)
  | succ j ih =>
    obtain ⟨n,t,a,b,c,r⟩ := ih
    by_cases z : X*3^n ≤ t
    · exact ⟨n,t,a,b,c,Or.inl z⟩
    obtain ⟨k,e,lo,hi,d⟩ := f.advance b a q
    refine ⟨n+(k+1),_,d,?_,?_,Or.inr ?_⟩
    · rw [pow_add,←mul_assoc]
      exact (Nat.mul_le_mul_right _ b).trans (Nat.le_add_right ..)
    · calc
        _ = Q*t*3^(k+1)+Q*e := by ring
        _ < Q*(X*3^n)*3^(k+1)+3^n*3^(k+1) :=
          Nat.add_lt_add_of_le_of_lt (by gcongr;omega) lo
        _ = _ := by rw [pow_add 3 n];ring
    have old := r.resolve_left z
    calc
      _ = j*3^n*3^(k+1)+3^n*3^(k+1) := by rw [pow_add];ring
      _ ≤ 3*Q*t*3^(k+1)+3*Q*e := Nat.add_le_add (Nat.mul_le_mul_right _ old) hi
      _ = _ := by ring

/-- An orbit concentrated above any target, with an arbitrarily small
one-sided error relative to its power of three. -/
theorem Drift.approximate (f : Drift M P) (h : M ≤ s) (v : P s)
    (q : 3 ≤ Q) (l : s ≤ X) :
    ∃ n w : ℕ, Q*w < 3^n ∧ P (X*3^n+w) := by
  obtain ⟨n,t,a,_,b,c⟩ := f.seek h v q l (3*Q*X)
  have d : X*3^n ≤ t := by
    rcases c with p | p
    · exact p
    rw [mul_assoc (3*Q)] at p
    exact Nat.le_of_mul_le_mul_left p (by positivity)
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le d
  rw [mul_add,mul_left_comm Q X,add_mul,one_mul,mul_comm Q X,mul_assoc] at b
  exact ⟨n,w,by omega,a⟩

end Erdos195.Yard

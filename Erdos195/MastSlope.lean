import Erdos195.KeelFull

/-! # Two-sided angular windows at the second and third steps -/

namespace Erdos195.Mast
open Erdos195.Keel

/-- A narrow, strictly one-sided interval adjoining ratio (j+1)/j. -/
def Arc (j : ℕ) (upper : Bool) (K a b : ℕ) :=
  0 < a ∧ if upper then (j+1)*a < j*b ∧ K*(j*b-(j+1)*a) < a
    else j*b < (j+1)*a ∧ K*((j+1)*a-j*b) < a

def Above (K x y : ℕ) := 0 < x ∧ 2*x < y ∧ K*(y-2*x) < x

def Safe (j : ℕ) (upper : Bool) (K H : ℕ) (r : ℕ → ℕ → Prop) :=
  ∀ x y, Arc j upper K x y → y ≤ H → r x y

structure Sector (j : ℕ) (upper : Bool) (K A B C : ℕ) : Prop where
  pos : 0 < A
  lo : A < B
  span : B+1 < C
  base : ∀ {a b}, 0 < a → B*a ≤ A*b → A*b ≤ C*a → Arc j upper K a b

variable {j K H A B C a b d : ℕ} {u : Bool} {r : ℕ → ℕ → Prop}

theorem Arc.ascend (h : Arc j u K a b) (hk : 0 < K) : a < b := by
  obtain ⟨p,h⟩ := h
  apply lt_of_mul_lt_mul_left' (a := j)
  rw [add_mul,one_mul] at h
  split at h
  · omega
  have := Nat.le_mul_of_pos_left (j*a+a-j*b) hk
  omega

theorem Arc.zoom (h : Arc j u K a b) (hd : 0 < d) : Arc j u K (a*d) (b*d) := by
  obtain ⟨p,h⟩ := h
  refine ⟨Nat.mul_pos p hd,?_⟩
  split at h <;> rename_i v <;> simp only [v,↓reduceIte,
      ←mul_assoc (j+1) a d,←mul_assoc j b d,←Nat.sub_mul,←mul_assoc K _ d] <;>
    exact ⟨Nat.mul_lt_mul_of_pos_right h.1 hd,Nat.mul_lt_mul_of_pos_right h.2 hd⟩

theorem Safe.zoom (v : Safe j u K H r) (hd : 0 < d) (h : Arc j u K a b)
    (hb : b*d ≤ H) : r (a*d) (b*d) := v _ _ (h.zoom hd) hb

def clear (A C : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => A*C^n*clear A C n

theorem clear_pos (ha : 0 < A) (hc : 0 < C) (n : ℕ) : 0 < clear A C n := by
  induction n with
  | zero => simp [clear]
  | succ n ih => rw [clear];positivity

theorem Sector.clear_pos (s : Sector j u K A B C) (n : ℕ) : 0 < clear A C n :=
  Mast.clear_pos s.pos (by have := s.span;omega) n

end Erdos195.Mast

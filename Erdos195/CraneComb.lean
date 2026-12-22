import Erdos195.CraneFork

/-! # Globally at most one branching exception node per ternary depth -/

namespace Erdos195.Crane
open Erdos195.Cable Finset

/-- A fixed finite offset test in every arithmetic chart. -/
def Pays (P : ℕ → Prop) := ∀ d a : ℕ, a < d → ∀ (s : Finset ℕ) (j : ℕ),
  Start (s.image (·+1)) → Split (s.image (·+1)) (j+1) → ∃ x ∈ s, P (a+d*x)

/-- The bad tree is binary, and has at most one fork at each depth. -/
structure Comb (P : ℕ → Prop) : Prop where
  porous : Porous 2 P
  branch : ∀ j x y z w, ¬ P x → ¬ P y → ¬ P z → ¬ P w →
    Fork j x y → Fork j z w → x%3^j = z%3^j

variable {P R : ℕ → Prop} {d a j x y z w : ℕ}

theorem Pays.branch (p : Pays P) (l : a < d)
    (b : ¬ P (a+d*x)) (c : ¬ P (a+d*y)) (e : ¬ P (a+d*z)) (f : ¬ P (a+d*w))
    (v : Fork j x y) (u : Fork j z w) : x%3^j = z%3^j := by
  induction j generalizing a d x y z w with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    by_cases g : x%3 = z%3
    · have low : a+d*(x%3) < d*3 := by
        have := Nat.mul_le_mul_left d (show x%3 ≤ 2 by omega)
        omega
      have r (n : ℕ) (h : x%3 = n%3) : a+d*(x%3)+d*3*(n/3)=a+d*n := by
        rw [h,add_assoc,mul_assoc,←mul_add,Nat.mod_add_div]
      have m := ih low (by rwa [r x rfl]) (by rwa [r y v.first]) (by rwa [r z g])
        (by rwa [r w (g.trans u.first)]) v.down u.down
      rw [pow_succ',Nat.mod_mul,Nat.mod_mul,m,g]
    obtain ⟨i,k⟩ := quad v u g
    obtain ⟨n,h,q⟩ := p _ _ l {x,y,z,w} j i k
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> contradiction

theorem Pays.comb (p : Pays P) (v : Porous 2 P) : Comb P := by
  refine ⟨v,fun j x y z w b c e f u t => ?_⟩
  apply p.branch (a := 0) (d := 1) (by decide) _ _ _ _ u t <;> simpa

theorem Comb.mono (h : Comb P) (v : ∀ x, P x → R x) : Comb R where
  porous := h.porous.mono v
  branch := fun j x y z w b c e f => h.branch j x y z w (b ∘ v _) (c ∘ v _) (e ∘ v _) (f ∘ v _)

end Erdos195.Crane

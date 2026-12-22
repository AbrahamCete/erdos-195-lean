import Erdos195.YardRound

/-! # Sparse ternary extra digits force arbitrarily long full dilation grids -/

namespace Erdos195.Yard
open Erdos195.Helm Erdos195.Spar Erdos195.RayMerge

variable {M t s : ℕ} {P : ℕ → Prop}

/-- A single occupied point propagation suffices. No lower bound is
required on the fraction of levels where the additional digit can be used. -/
theorem Drift.grid (f : Drift M P) (h : M ≤ s) (v : P s) (R : ℕ) :
    ∃ t : ℕ, s ≤ t ∧ ∀ i : ℕ, 0 < i → i ≤ R → P (i*t) := by
  induction R with
  | zero => exact ⟨s,le_rfl,fun _ l u => False.elim (by omega)⟩
  | succ R ih =>
    obtain ⟨t,l,a⟩ := ih
    obtain ⟨k,z,d,b⟩ := f.aim h v l (Nat.succ_pos R)
    have ts := Nat.le_mul_of_pos_right t (show 0<3^k by positivity)
    refine ⟨t*3^k+z,by omega,?_⟩
    intro i p q
    by_cases e : i = R+1
    · rwa [e]
    have big := (h.trans l).trans (Nat.le_mul_of_pos_left t p)
    have gap := lt_of_le_of_lt (Nat.mul_le_mul_right z q) d
    rw [mul_add,←mul_assoc]
    exact f.pad big (a i p (by omega)) k _ gap

/-- The rise is read from the fixed negative anchor -1. -/
def Lift (A : Ray) (t : ℕ) := clock A t < clock A (2*t)

variable {A : Ray}

theorem ignite (a : Function.Injective A) (p : 0 < M) :
    ∃ s : ℕ, M ≤ s ∧ Lift A s := by
  classical
  have v : ∃ t : ℕ, ∃ s : ℕ, M ≤ s ∧ clock A s = t := ⟨_,M,le_rfl,rfl⟩
  obtain ⟨s,g,c⟩ := Nat.find_spec v
  refine ⟨s,g,lt_of_le_of_ne ?_ ?_⟩
  · rw [c]
    exact Nat.find_min' v ⟨2*s,by omega,rfl⟩
  exact a.ne (by omega)

end Erdos195.Yard

import Erdos195.BobbinTable
import Erdos195.SpoolSpine

/-!
# An unconditional test along the odd spine

At every starting depth the 81-point test must fail at some depth
no farther away than the current rank of coordinate −2. In particular
the first round cannot be enforced throughout a tree, even if each
individual residue class chooses its own shuffle.
-/

namespace Erdos195.Bobbin

open Spool (spine)

variable {p : Ranking}

theorem Local.drop (a : Local p) (i : Function.Injective p) (h : FourFree p) :
    p 5 < p (-2) := by
  have v : p (-1) < p (-2) := by
    rcases lt_or_gt_of_ne (i.ne (show (-1:ℤ) ≠ -2 by decide)) with w|w
    · exact w
    exact (impossible ⟨p,i,h,a,w⟩).elim
  have u := (a 0 0 (-1) (by decide) (by decide)
    (by decide) (by decide) (by decide)).1
  rw [show slot 0 0 (-1) = -1 by decide] at u
  have w := h 0 (-1) u
  rw [show (2*(-1)-0 : ℤ) = -2 by decide,
      show (3*(-1)-2*0 : ℤ) = -3 by decide] at w
  have z := (a 2 1 (-1) (by decide) (by decide)
    (by decide) (by decide) (by decide)).2 (by decide)
  rw [show slot 2 1 1 = 5 by decide, show slot 2 1 (-1) = -3 by decide] at z
  exact z.trans (lt_of_le_of_ne (le_of_not_gt (w v)) (i.ne (by decide)))

theorem descend (i : Function.Injective p) (h : FourFree p) (k : ℕ) :
    Function.Injective (p ∘ spine k) ∧ FourFree (p ∘ spine k) := by
  induction k with
  | zero => exact ⟨i,h⟩
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · intro x y h
      have : 1-2*x = 1-2*y := ih.1 (a₁ := 1-2*x) (a₂ := 1-2*y) h
      omega
    intro x y a b c
    change (p ∘ spine k) (1-2*y) < (p ∘ spine k) (1-2*(2*y-x)) at b
    change (p ∘ spine k) (1-2*(2*y-x)) < (p ∘ spine k) (1-2*(3*y-2*x)) at c
    rw [show 1-2*(2*y-x) = 2*(1-2*y)-(1-2*x) by omega] at b c
    rw [show 1-2*(3*y-2*x) = 3*(1-2*y)-2*(1-2*x) by omega] at c
    exact ih.2 _ _ a b c

/-- A bound in terms of actual emission times, not relative priorities. -/
theorem escape (i : Function.Injective p) (h : FourFree p) (K : ℕ) :
    ∃ k, K ≤ k ∧ k ≤ K + p (spine K (-2)) ∧ ¬ Local (p ∘ spine k) := by
  by_contra! h'
  have cost (j : ℕ) (u : j ≤ p (spine K (-2))+1) :
      j + p (spine (K+j) (-2)) ≤ p (spine K (-2)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have t := ih (by omega)
      obtain ⟨a,b⟩ := descend i h (K+j)
      have v := (h' (K+j) (by omega) (by omega)).drop a b
      change p (spine (K+j) 5) < p (spine (K+j) (-2)) at v
      rw [← Nat.add_assoc, spine, show (1-2*(-2) : ℤ) = 5 by decide]
      omega
  have := cost _ le_rfl
  omega

/-- In a seeded tree every node emits one entry from each child before
revisiting either of them; the first child is always the zero branch. -/
def Seeded (p : Ranking) : Prop :=
  ∀ k r t, Valid k r → t ≠ 0 → Round p k r t

theorem Seeded.down (a : Seeded p) : Seeded (fun x => p (1-2*x)) := by
  intro k r t b e
  have w : Valid (k+1) (1-2*r) := by
    unfold Valid at *
    rw [low, pow_succ]
    omega
  have v := a (k+1) (1-2*r) t w e
  have id (s : ℤ) : 1-2*slot k r s = slot (k+1) (1-2*r) s := by
    unfold slot
    ring
  simp only [Round, id]
  exact v

theorem Seeded.obstruction (a : Seeded p) (i : Function.Injective p) :
    ¬ FourFree p := by
  intro h
  have b (k : ℕ) : Seeded (p ∘ spine k) := by
    induction k with
    | zero => exact a
    | succ k ih => exact ih.down
  obtain ⟨k,_,_,w⟩ := escape i h 0
  exact w (fun l r t _ u e _ _ => b k l r t u e)

end Erdos195.Bobbin

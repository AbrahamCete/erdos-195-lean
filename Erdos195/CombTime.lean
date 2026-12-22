import Erdos195.CombDual

/-!
# Translating the test to a single time axis

Do not restart the clock past the history. All four entries of the
new arithmetic progression are fresh at the original time.
-/

namespace Erdos195.Comb
open Erdos195.RayMerge Erdos195.Ferry

/-- History may include arbitrary outliers up to its actual radius. -/
structure History (p : Ranking) (T R : ℕ) : Prop where
  size : 83 ≤ R
  core : ∀ z : ℤ, -83 ≤ z → z ≤ 83 → p z < T
  cap : ∀ z : ℤ, p z < T → -(R:ℤ) ≤ z ∧ z ≤ R

def back (R i : ℕ) : ℤ := 4*(R:ℤ)-i
def front (R u : ℕ) : ℤ := 4*(R:ℤ)+1+u
def mirror (p : Ranking) : Ranking := fun z => p (-z)

variable {p : Ranking} {T R N : ℕ}

theorem History.rim (h : History p T R) :
    Rim (fun i => p (back R i) < T) R := by
  refine ⟨h.size, ?_, ?_⟩
  · intro x ex
    have := h.cap _ ex
    unfold back at this
    omega
  · exact fun x l r => h.core _ (by unfold back; omega) (by unfold back; omega)

theorem History.mirror (h : History p T R) : History (Comb.mirror p) T R := by
  refine ⟨h.size,fun z a b => h.core _ (by omega) (by omega),?_⟩
  intro z a
  obtain ⟨u,v⟩ := h.cap (-z) a
  omega

theorem mirror_free (h : FourFree p) : FourFree (mirror p) := by
  intro x y g
  have v := h (-x) (-y) g
  rw [show 2*(-y)-(-x) = -(2*y-x) by omega,
      show 3*(-y)-2*(-x) = -(3*y-2*x) by omega] at v
  exact v

/-- The selected four has the form 2z-x, z, x, 2x-z.
The right pair is reversed. Either the left pair is also reversed
in its own outward coordinates, or it supplies a genuine push. -/
def Witness (p : Ranking) (T R N : ℕ) (z : ℤ) : Prop :=
  ∃ x : ℤ, (N:ℤ) ≤ x ∧ x ≤ 3*(N:ℤ)+8*R ∧
    T ≤ p (2*z-x) ∧ T ≤ p z ∧ T ≤ p x ∧ T ≤ p (2*x-z) ∧
    p (2*x-z) < p x ∧
    (p (2*z-x) < p z ∨ (p z < p (2*z-x) ∧ p z < p x))

theorem witness {F : ℕ → Prop} (h : History p T R) (a : Function.Injective p)
    (b : FourFree p) (c : Cover (fun i => p (back R i) < T) F (8*R))
    (fresh : ∀ f, f ≤ 8*R → F f → T ≤ p (back R f)) (d : 9*R < N) :
    ∃ f, f ≤ 8*R ∧ F f ∧ Witness p T R N (back R f) := by
  let A : Ray := fun u => p (front R u)
  have ai : Function.Injective A := by
    intro x y eq
    have := a (show p (front R x) = p (front R y) from eq)
    unfold front at this
    omega
  have old (u) : T ≤ A u := by
    apply le_of_not_gt
    intro e
    have := h.cap _ e
    unfold front at this
    omega
  obtain ⟨u,f,g,w,fm,t⟩ := c.turn (N := N-(4*R+1)) ai (by
    intro u e _ _ v s
    obtain ⟨r,k⟩ := s
    unfold A at r k
    rw [show front R (2*u+e+1) = 2*front R u-back R e by unfold front back; omega] at r k
    rw [show front R (3*u+2*e+2) = 3*front R u-2*back R e by unfold front back; omega] at k
    exact b (back R e) (front R u) (v.trans_le (old u)) r k)
  unfold Turn A at t
  rw [show front R (2*u+f+1) = 2*front R u-back R f by unfold front back; omega] at t
  unfold Band at g
  let x := front R u
  let z := back R f
  have lo : (N:ℤ) ≤ x := by unfold x front; omega
  have hi : x ≤ 3*(N:ℤ)+8*R := by unfold x front; omega
  have l : -(4*(R:ℤ)) ≤ z := by unfold z back; omega
  have r : z ≤ 4*(R:ℤ) := by unfold z back; omega
  have out : T ≤ p (2*z-x) := by
    by_contra! o
    have := h.cap _ o
    omega
  have far : T ≤ p (2*x-z) := by
    by_contra! o
    have := h.cap _ o
    omega
  refine ⟨f,w,fm,x,lo,hi,out,fresh f w fm,old u,far,t,?_⟩
  rcases lt_or_gt_of_ne (a.ne (show 2*z-x ≠ z by omega)) with k|k
  · exact .inl k
  refine .inr ⟨k,lt_of_le_of_ne (le_of_not_gt ?_) (a.ne (show z ≠ x by omega))⟩
  intro v
  have q := b (2*x-z) x t
  rw [show 2*x-(2*x-z) = z by omega,show 3*x-2*(2*x-z) = 2*z-x by omega] at q
  exact q v k

end Erdos195.Comb

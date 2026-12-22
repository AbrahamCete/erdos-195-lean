import Erdos195.FerryChart

/-!
# An interlaced two-by-two hook

On the second ray mark positions f, f+t, f+4t, f+5t. Use the
two inner positions for shots and the two outer ones for turns.
Each middle site in a shot is also the middle site in a turn, at
the other input. The two shots have a common last site.
-/

namespace Erdos195.Comb
open Erdos195.RayMerge Erdos195.Ferry

/-- All four positions are at most R. The pattern services residue m
of a proposed final site; the two middle anchors differ by 3t. -/
structure Hook (E F : ℕ → Prop) (R m f t : ℕ) : Prop where
  pos : 0 < t
  bound : f+5*t ≤ R
  left : F f
  first : E (f+t)
  last : E (f+4*t)
  right : F (f+5*t)
  serves : (2*(f+t)+2) % 3 = m % 3

def Cover (E F : ℕ → Prop) (R : ℕ) : Prop :=
  ∀ m : ℕ, ∃ f t, Hook E F R m f t

def Band (N R x : ℕ) : Prop := N ≤ x ∧ x ≤ 3*N+2*R+2

/-- A forward shot to E or a reverse first comparison at F. -/
def Contact (A : Ray) (E F : ℕ → Prop) (N R : ℕ) : Prop :=
  (∃ x e, Band N R x ∧ e ≤ R ∧ E e ∧ Shot A x e) ∨
  (∃ x f, Band N R x ∧ f ≤ R ∧ F f ∧ Turn A x f)

variable {A : Ray} {E F : ℕ → Prop} {N R m f t : ℕ}

theorem lift (a : Function.Injective A) (d : ¬ Contact A E F N R)
    {x : ℕ} (b : Band N R x) (le : f ≤ R) (hf : F f) :
    A x < A (2*x+f+1) := by
  apply lt_of_le_of_ne (le_of_not_gt _) (a.ne (by omega))
  exact fun v => d (.inr ⟨x,f,b,le,hf,v⟩)

/-- At the lower-ranked input the other turn has already supplied
the first comparison in the shot. So its second comparison must fail. -/
theorem stitch (a : Function.Injective A) (d : ¬ Contact A E F N R)
    {x y e : ℕ} (u : Band N R x) (v : Band N R y)
    (i : e ≤ R) (j : E e) (l : f ≤ R) (r : F f)
    (id : 2*x+e = 2*y+f) (z : A x ≤ A y) :
    A (3*x+2*e+2) < A (2*x+e+1) := by
  have g := lift a d v l r
  rw [← id] at g
  apply lt_of_le_of_ne (le_of_not_gt _) (a.ne (by omega))
  exact fun h => d (.inl ⟨x,e,u,i,j,z.trans_lt g,h⟩)

/-- Pull from a large final site to a strictly higher rank near 2m/3.
No internal progression or totality condition on the second ray is used. -/
theorem Hook.pull (p : Hook E F R m f t) (a : Function.Injective A)
    (d : ¬ Contact A E F N R) (i : 3*N+2*R+2 ≤ m)
    (j : m ≤ 3*(3*N+2*R+2)) :
    ∃ z, 2*m ≤ 3*z+R+1 ∧ 3*z < 2*m ∧ A m < A z := by
  obtain ⟨_,b,l,r,s,k,w⟩ := p
  let x := (m-(2*(f+t)+2))/3
  let y := (m-(2*(f+4*t)+2))/3
  have gx : 3*x+2*(f+t)+2 = m := by unfold x; omega
  have gy : 3*y+2*(f+4*t)+2 = m := by unfold y; omega
  have bx : Band N R x := by unfold Band; omega
  have by' : Band N R y := by unfold Band; omega
  rcases le_total (A x) (A y) with q|q
  · have h := stitch a d bx by' (by omega) r b k (by omega) q
    rw [gx] at h
    exact ⟨_,by omega,by omega,h⟩
  have h := stitch a d by' bx (by omega) s (by omega) l (by omega) q
  rw [gy] at h
  exact ⟨_,by omega,by omega,h⟩

end Erdos195.Comb

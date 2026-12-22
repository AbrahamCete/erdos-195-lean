import Erdos195.FoamShift

/-! # One late site with an entire class of early parents -/

namespace Erdos195.Foam
open Erdos195.Cable Erdos195.Crane Finset

/-- Every indicated offset yields an actual edge across the *same*
cut to the *same* landing site. -/
def Gather (A : ℕ → ℕ) (k M Q q T m : ℕ) :=
  T ≤ A m ∧ ∀ r : ℕ, r ≤ Q → r%M=q%M → ∃ n, Parent k r m n ∧ A n < T

/-- Count a source only once. -/
def Band (A : ℕ → ℕ) (k M Q : ℕ) (s : Finset ℕ) (T i : ℕ) :=
  ∃ q ∈ s, ∃ m : ℕ, Parent k q m i ∧ Gather A k M Q q T m

variable {s : Finset ℕ} {k D q r m M L Q T : ℕ} {P : ℕ → Prop} {A f : ℕ → ℕ}

theorem Parent.link {n y : ℕ} (p : 0 < k) (v : k ≤ 2) (c : q ≤ Q)
    (w : Parent k q m n) (l : m ≤ y) (b : y < m+D) :
    Link (slope k) (Q+2*D) n y := by
  obtain ⟨t,a,e,z⟩ := w
  apply Cable.link p (q := q+k*(y-m))
  · interval_cases k <;> omega
  interval_cases k <;> omega

/-- If any alternative parent is still new, follow that one backwards.
A crossed edge is therefore charged only when the entire class is old. -/
theorem Field.choose (g : Field s k D P f) (p : 0 < k) (v : k ≤ 2)
    (u : s.sup id ≤ Q) (w : 4*(L+Q+1) ≤ m) (l : P m) (high : T ≤ A m) :
    ∃ n : ℕ, L ≤ n ∧ n < m ∧ P n ∧ (∃ r, r ≤ Q ∧ Parent k r m n) ∧
      (A n < T → Band A k ((k+1)*D) Q s T n) := by
  obtain ⟨q,a,z⟩ := g.choices p v u w l
  have small := (le_sup (f := id) a).trans u
  by_cases b : ∃ r : ℕ, r ≤ Q ∧ r%((k+1)*D)=q%((k+1)*D) ∧
      ∃ n, L ≤ n ∧ n < m ∧ P n ∧ Parent k r m n ∧ T ≤ A n
  · obtain ⟨r,c,_,n,i,j,o,t,h⟩ := b
    exact ⟨n,i,j,o,⟨r,c,t⟩,fun e => False.elim (e.not_ge h)⟩
  obtain ⟨n,i,j,o,t⟩ := z q small rfl
  refine ⟨n,i,j,o,⟨q,small,t⟩,fun _ => ⟨q,a,m,t,high,fun r h e => ?_⟩⟩
  obtain ⟨x,lx,ux,gx,y⟩ := z r h e
  exact ⟨x,y,lt_of_not_ge fun f => b ⟨r,h,e,x,lx,ux,gx,y,f⟩⟩

end Erdos195.Foam

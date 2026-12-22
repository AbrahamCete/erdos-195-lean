import Erdos195.FerryChart
import Erdos195.RayMerge

/-!
# An interleaving-independent pair of 2+2 demands

Write the negative sites as signed integers, not absolute values.
Each of the six comparisons is internal to one ray. Reordering *all*
the switches, and even reordering any bounded central region, cannot
resolve such witnesses arbitrarily far out.
-/

namespace Erdos195.Rivet

open RayMerge Ferry

/-- A signed diagram of two **strictly** crossing direct demands. -/
structure Hook (p : Ranking) (b c x w : ℤ) : Prop where
  bpos : 0 ≤ b
  cneg : c < 0
  xpos : 0 ≤ x
  wneg : w < 0
  first : p (2*b-c) < p b
  right : p b < p x
  remote : p x < p (2*x-w)
  return_ : p (2*w-x) < p w
  left : p w < p c
  last : p c < p (2*c-b)

def Knot (A B : RayMerge.Ray) (b c x w : ℕ) : Prop :=
  A b < A x ∧ B w < B c ∧ Push A B x w ∧ Push B A c b

/-- Moving a frontier by any finite number of sites is immaterial. -/
def Offshore (A B : RayMerge.Ray) : Prop :=
  ∀ N : ℕ, ∃ b c x w, N ≤ b ∧ N ≤ c ∧ N ≤ x ∧ N ≤ w ∧ Knot A B b c x w

variable {p : Ranking} {b c x w : ℤ} {A B A' B' : RayMerge.Ray}

theorem Hook.knot (h : Hook p b c x w) :
    Knot (RayMerge.right p) (RayMerge.left p)
      b.toNat (-1-c).toNat x.toNat (-1-w).toNat := by
  obtain ⟨hb,hc,hx,hw,f,r,s,t,l,u⟩ := h
  unfold Knot Push Turn RayMerge.right RayMerge.left
  have eb : (b.toNat:ℤ) = b := by omega
  have ex : (x.toNat:ℤ) = x := by omega
  have ec : (-1:ℤ)-(-1-c).toNat = c := by omega
  have ew : (-1:ℤ)-(-1-w).toNat = w := by omega
  rw [eb,ex,ec,ew]
  refine ⟨r,l,⟨?_,?_⟩,?_,?_⟩
  · rwa [show ((2*x.toNat+(-1-w).toNat+1:ℕ):ℤ) = 2*x-w by omega]
  · rwa [show (-1:ℤ)-(2*(-1-w).toNat+x.toNat+1:ℕ) = 2*w-x by omega]
  · rwa [show (-1:ℤ)-(2*(-1-c).toNat+b.toNat+1:ℕ) = 2*c-b by omega]
  · rwa [show ((2*b.toNat+(-1-c).toNat+1:ℕ):ℤ) = 2*b-c by omega]

/-- Same-ray precedence beyond an arbitrary cutoff; neither a common
clock nor any comparison touching the central interval is needed. -/
def Keeps (A A' : RayMerge.Ray) (N : ℕ) : Prop :=
  ∀ i j, N ≤ i → N ≤ j → A i < A j → A' i < A' j

theorem Offshore.rectangle (h : Offshore A B) {N : ℕ}
    (a : Keeps A A' N) (d : Keeps B B' N) :
    ∃ b c x w, N ≤ b ∧ N ≤ c ∧ N ≤ x ∧ N ≤ w ∧
      A' b < A' x ∧ B' w < B' c ∧ Ahead A' B' x w ∧ Ahead B' A' c b := by
  obtain ⟨b,c,x,w,k,l,m,n,hx,hw,⟨p₁,p₂⟩,p₃,p₄⟩ := h N
  refine ⟨b,c,x,w,k,l,m,n,a _ _ k m hx,d _ _ n l hw,
    Push.ahead ⟨a _ _ m (by omega) p₁,d _ _ (by omega) n p₂⟩,
    Push.ahead ⟨d _ _ l (by omega) p₃,a _ _ (by omega) k p₄⟩⟩

theorem Offshore.cross (h : Offshore A B) {N : ℕ}
    (a : Keeps A A' N) (d : Keeps B B' N) : ¬ NoCross A' B' := by
  obtain ⟨b,c,x,w,_,_,_,_,r,s,t,u⟩ := h.rectangle a d
  exact fun z => z _ _ _ _ r.le s.le t u

theorem Offshore.noRepair (h : Offshore A B) {N : ℕ} (q : Ranking)
    (i : Function.Injective q)
    (a : Keeps A (right q) N) (d : Keeps B (left q) N) : ¬ FourFree q := by
  intro f
  apply h.cross a d
  exact (merge_iff (right_inj i) (left_inj i)).mp
    ⟨q,i,f,Same.refl _,Same.refl _⟩ |>.2.2

end Erdos195.Rivet

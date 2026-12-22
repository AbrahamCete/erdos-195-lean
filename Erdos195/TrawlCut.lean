import Erdos195.TrawlCross
import Erdos195.FerryWave

/-!
# Every prefix, every more distant scale, both directions

Use the spatial radius of a particular prefix, not a prescribed
growth rate. A source at index j and target at x give FOUR sites
with step h = x+j+1. Only the source has been visited. The other
three include the inversion x+h before x on the target arm.
-/

namespace Erdos195.Trawl
open Erdos195.RayMerge Erdos195.Ferry Finset

variable {A B : Ray} {S T : Finset ℕ} {M N t x j : ℕ}

def History (A : Ray) (S : Finset ℕ) (M t : ℕ) : Prop :=
  (∀ i ∈ S, A i < t) ∧ (∀ i, M ≤ i → t ≤ A i)

theorem History.inside (a : History A S M t) : Inside A S M :=
  ⟨fun i e => lt_of_not_ge (fun g => (a.1 i e).not_ge (a.2 i g)),
   fun i e _ g => (a.1 i e).trans_le (a.2 _ g)⟩

theorem History.fresh (a : History A S M t) (b : History B T M t) (z : M ≤ N)
    (u : j ∈ T) (v : x ∈ arrows B A N j) :
    let h := x+j+1
    N < h ∧ h ≤ 1280*N ∧ B j < t ∧ t ≤ B (j+h) ∧
      t ≤ A (x+h) ∧ A (x+h) < A x ∧ Ahead B A j x := by
  obtain ⟨r,s,p⟩ := mem_arrows.mp v
  have g : A (x+(x+j+1)) < A x := by
    rw [show x+(x+j+1) = 2*x+j+1 by omega]
    exact p.2
  exact ⟨by omega,s,b.1 _ u,b.2 _ (by omega),a.2 _ (by omega),g,p.ahead⟩

theorem history (a : Function.Injective A) (b : Function.Injective B)
    (ab : Leads A B) (ba : Leads B A)
    (s : History A S M t) (u : History B T M t) (z : M ≤ N) :
    Profile A B S N ∧ Profile B A T N := by
  have v : Braced (fun x y => A x < B y) S T M :=
    ⟨fun i e _ g => (s.1 i e).trans_le (u.2 _ g),
     fun j e _ g => ((u.1 j e).trans_le (s.2 _ g)).not_gt⟩
  have h : RayMerge.Path A B (fun x y => A x < B y) :=
    ⟨fun f i j => (i.trans_lt f).trans_le j,
      fun f => ab _ _ f,fun f => (ba _ _ f).not_gt⟩
  exact both a b h s.inside u.inside v z

/-- A fixed radius for this prefix keeps working for *all* larger
scales. S and T may be arbitrary subsets of the old indices. -/
theorem signed {p : Ranking} (a : Function.Injective p) (h : FourFree p)
    (s : History (right p) S M t) (u : History (left p) T M t)
    (z : M ≤ N) :
    Profile (right p) (left p) S N ∧ Profile (left p) (right p) T N := by
  obtain ⟨_,_,ab,ba⟩ := (split_iff a).mp h
  exact history (right_inj a) (left_inj a) ab ba s u z

theorem fleets {p : Ranking} (a : Function.Injective p) (h : FourFree p)
    (s : History (right p) S M t) (u : History (left p) T M t)
    (z : M ≤ N) (v : 2 ≤ S.card) (w : 2 ≤ T.card) :
    S.card ^ 2 ≤ 576 * mass (right p) (left p) S N ∧
    T.card ^ 2 ≤ 576 * mass (left p) (right p) T N := by
  obtain ⟨r,l⟩ := signed a h s u z
  exact ⟨r.quadratic v,l.quadratic w⟩

/-- No shared time axis or internal cleanness needed. -/
theorem remote (a : Function.Injective A) (b : Function.Injective B)
    (h : NoCross A B) (T : Finset ℕ) :
    ∃ M, ∀ N ≥ M, Profile B A T N := by
  let U := T.sup id
  have w (j) (e : j ∈ T) : j ≤ U := le_sup (f := id) e
  obtain ⟨L,v⟩ := ready a b U
  refine ⟨L+2*U+1,fun N z => profile a ⟨?_,?_⟩ ?_⟩
  · intro j e
    have := w _ e
    omega
  · intro j e y k
    have := w _ e
    have o := v L le_rfl _ this (y-(2*j+1)) (by omega)
    rw [show 2*j+(y-(2*j+1))+1 = y by omega] at o
    exact o.1
  intro j e x l _ f
  exact noCross_iff.mp h _ _ (f.ahead B).demand (v N (by omega) _ (w _ e) x l).2

theorem offshore (a : Function.Injective A) (b : Function.Injective B)
    (h : NoCross A B) (S T : Finset ℕ) :
    ∃ M, ∀ N ≥ M, Profile A B S N ∧ Profile B A T N := by
  obtain ⟨u,i⟩ := remote a b h T
  obtain ⟨v,j⟩ := remote b a h.flip S
  exact ⟨max u v,fun N z => ⟨j N (by omega),i N (by omega)⟩⟩

end Erdos195.Trawl

import Erdos195.RivetRemix

/-!
# Unbounded grids of strict rectangles at thin-clock stages

A proposed repair may use any clock at all. Either its positive
tail already contains fours, or every sufficiently late even stage
of the original plan produces a grid of strict opposite 2+2 demands.
-/

namespace Erdos195.Rivet
open Thin Island RayMerge

variable {p : Plan} {i n : ℕ} {f : ℕ ≃ ℤ}

def Protected (f : ℕ ≃ ℤ) (n : ℕ) : Prop :=
  ∀ a b : ℤ, n ≤ b → b < a → ¬ Four f b a

theorem grid (r : Remix p f) (h : Protected f n) (hi : i%2 = 0) (hn : n ≤ i) :
    ∃ A B P : ℤ, 0 < P ∧ ∀ u v : ℕ, u ≤ i → v ≤ i →
      let a := A + (u:ℤ)*P
      let b := B + (v:ℤ)*P
      4*(p.K i:ℤ) < b ∧ 4*(p.K i:ℤ) < a-2*b ∧
      ∀ M N : ℤ, p.K i ≤ M → M ≤ 2*(p.K i:ℤ) →
        20*(p.limit i:ℤ) ≤ N → N ≤ 21*(p.limit i:ℤ) →
        ∃ x w : ℤ, M < x ∧ x ≤ M+4 ∧ -N-5 ≤ w ∧ w < -N-1 ∧
          Hook f.symm b (2*b-a) x w := by
  obtain ⟨A,B,P,hP,t⟩ := fast_grid p i
  refine ⟨A,B,P,hP,?_⟩
  intro u v hu hv
  obtain ⟨q,y,z,e⟩ := t u v hu hv
  have := p.big i
  have := q.first
  have := q.second
  have := p.large i (A+u*P)
  refine ⟨e,by omega,?_⟩
  intro M N l k g j
  obtain ⟨x,w,o,b,c,d,a⟩ := clamp r hi q y z M N l k g j
  exact ⟨x,w,o,b,c,d,a.resolve_left (h _ _ (by omega) (by omega))⟩

theorem thin (r : Remix p f) (h : Protected f n) :
    Offshore (right f.symm) (left f.symm) := by
  intro N
  let i := 2*(N+n+1)
  have hi : N ≤ i := by unfold i; omega
  obtain ⟨A,B,P,_,z⟩ := grid (i := i) r h (by unfold i; omega) (by unfold i; omega)
  obtain ⟨l,m,t⟩ := z 0 0 (by omega) (by omega)
  have := p.big i
  have := p.limit_large i
  obtain ⟨x,w,o,b,c,d,q⟩ :=
    t (p.K i) (20*p.limit i) le_rfl (by omega) le_rfl (by omega)
  exact ⟨_,_,_,_,by omega,by omega,by omega,by omega,q.knot⟩

/-- Only the eventual internal order on the positive ray must be
embeddable in a clean order. -/
theorem thin_cross (r : Remix p f) {A : RayMerge.Ray}
    (d : Keeps (right f.symm) A n) (c : Clean A) :
    Offshore (right f.symm) (left f.symm) :=
  thin (n := n) r fun _ _ z y => veto z y d c

/-- No assumption of cleanliness on either ray or the new ranking. -/
theorem thin_reschedule (r : Remix p f) {q : Ranking} (i : Function.Injective q)
    (a : Keeps (right f.symm) (right q) n) (d : Keeps (left f.symm) (left q) n) :
    Outlying q := by
  by_contra v
  obtain ⟨m,h⟩ := not_forall.mp v
  have l : Protected f (m+n) := by
    rintro u b k t ⟨j,o,y⟩
    have carry (x z : ℤ) (b : n ≤ x) (c : n ≤ z) (u : f.symm x < f.symm z) :
        q x < q z := by
      have := a x.toNat z.toNat (by omega) (by omega)
      simpa only [right,Int.toNat_of_nonneg (by omega : 0 ≤ x),
        Int.toNat_of_nonneg (by omega : 0 ≤ z)] using this
        (by simpa only [right,Int.toNat_of_nonneg (by omega : 0 ≤ x),
          Int.toNat_of_nonneg (by omega : 0 ≤ z)] using u)
    exact h ⟨b,u,by omega,by omega,by omega,by omega,carry _ _ (by omega) (by omega) j,
      carry _ _ (by omega) (by omega) o,carry _ _ (by omega) (by omega) y⟩
  exact v ((thin r l).many i a d)

end Erdos195.Rivet

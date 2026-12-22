import Erdos195.WinchSquare

/-!
# One of two independently prescribed cuts must be crossed in time

A first direct arrow whose target is still below the opposite cut
can be fed into that cut with a strictly larger step. Two feeds
return to the original residue and strictly increase the source.
-/

namespace Erdos195.Winch
open Erdos195.RayMerge Finset

variable {B A : Ray} {T U g r j x : ℕ}

theorem Row.feed (k : Row B A T g r j x) (h : r < g)
    (a : Function.Injective A) (b : Function.Injective B) (d : Clean B)
    (i : A x ≤ U) :
    ∃ s t, Row A B U g (g-1-r) s t ∧ Link B A j x U s t := by
  obtain ⟨s,t,v⟩ := k.tooth.link a b d i
  have e := (Nat.modEq_iff_dvd' v.source).mpr (dvd_trans k.route.1 v.hook.track)
  have w := Nat.le_of_dvd (show 0 < x+j+1 by omega) k.route.1
  have := v.source
  have := k.tooth.lower
  refine ⟨s,t,⟨v.hook.tooth,v.hook.old,v.hook.fresh,(k.other h).trans e,
    k.route.trans v.hook.route,by omega⟩,v⟩

/-- Only one initial pair is needed. The opposite cut is free. -/
theorem escape (a : Function.Injective A) (b : Function.Injective B)
    (c : Clean A) (d : Clean B) (o : Open B T g) (h : r < g) (U : ℕ) :
    (∃ j x, Row B A T g r j x ∧ U < A x) ∨
    (∃ i y, Row A B U g (g-1-r) i y ∧ T < B y) := by
  let S : Set ℕ := {j | ∃ x, Row B A T g r j x}
  have f : S.Finite := by
    refine ((Set.finite_Iic T).preimage b.injOn).subset ?_
    rintro j ⟨_,u⟩
    exact u.old
  obtain ⟨u,v⟩ := row a b c o h
  obtain ⟨j,l,m⟩ := exists_max_image f.toFinset id ⟨u,f.mem_toFinset.mpr v⟩
  obtain ⟨x,k⟩ := f.mem_toFinset.mp l
  rcases lt_or_ge U (A x) with t|t
  · exact .inl ⟨j,x,k,t⟩
  obtain ⟨i,y,p,w⟩ := k.feed h a b d t
  rcases lt_or_ge T (B y) with q|q
  · exact .inr ⟨i,y,p,q⟩
  obtain ⟨j',x',p',w'⟩ := p.feed (by omega) b a c q
  rw [show g-1-(g-1-r) = r by omega] at p'
  have : j' ≤ j := m j' (f.mem_toFinset.mpr ⟨x',p'⟩)
  have := w.target
  have := w'.source
  omega

theorem open_square (a : Function.Injective A) (b : Function.Injective B)
    (c : Clean A) (d : Clean B) (o : Open B T g) (p : Open A U g) (h : r < g) :
    ∃ v w, Pair A B T U g r v w ∧ (U < A v.2 ∨ T < B w.2) := by
  rcases escape a b c d o h U with ⟨j,x,l,t⟩|⟨i,y,k,z⟩
  · obtain ⟨i,y,k⟩ := row b a d p (show g-1-r < g by omega)
    exact ⟨(j,x),(i,y),⟨l,k,h⟩,.inl t⟩
  obtain ⟨j,x,l⟩ := row a b c o h
  exact ⟨(j,x),(i,y),⟨l,k,h⟩,.inr z⟩

end Erdos195.Winch

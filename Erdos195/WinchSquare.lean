import Erdos195.WinchLabels

/-!
# Opposite angular demands on one signed residue class

At every pair of independent admissible rank cuts there are direct
opposite 2+2 demands. Their steps differ by a ratio of two integers
with prime factors at most 23. The two sources need not be adjacent
to their targets on the common mesh.
-/

namespace Erdos195.Winch
open Erdos195.RayMerge Erdos195.Ferry

variable {B A : Ray} {T U g r j x i y : ℕ}

/-- The two sources lie in complementary ray coordinates. -/
structure Pair (A B : Ray) (T U g r : ℕ) (v w : ℕ × ℕ) : Prop where
  left : Row B A T g r v.1 v.2
  right : Row A B U g (g-1-r) w.1 w.2
  proper : r < g

theorem square (a : Function.Injective A) (b : Function.Injective B)
    (c : Clean A) (d : Clean B) (o : Open B T g) (p : Open A U g) (h : r < g) :
    ∃ v w, Pair A B T U g r v w := by
  obtain ⟨j,x,k⟩ := row a b c o h
  obtain ⟨i,y,l⟩ := row b a d p (show g-1-r < g by omega)
  exact ⟨(j,x),(i,y),k,l,h⟩

theorem Row.other (v : Row B A T g r j x) (h : r < g) : g-1-r ≡ x [MOD g] := by
  have e : (g-1-r)+(r+1) ≡ x+(j+1) [MOD g] := by
    rw [show (g-1-r)+(r+1) = g by omega,← Nat.add_assoc]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).trans
      (Nat.modEq_zero_iff_dvd.mpr v.route.1).symm
  exact Nat.ModEq.add_right_cancel (v.residue.add_right 1) e

theorem Pair.matching (p : Pair A B T U g r (j,x) (i,y)) :
    x ≡ i [MOD g] ∧ j ≡ y [MOD g] := by
  have m := p.proper
  have k := p.right.other (by omega)
  rw [show g-1-(g-1-r) = r by omega] at k
  exact ⟨(p.left.other m).symm.trans p.right.residue,p.left.residue.symm.trans k⟩

theorem Pair.cross (p : Pair A B T U g r (j,x) (i,y)) (a : A x ≤ A i)
    (b : B y ≤ B j) :
    A x ≤ A i ∧ B y ≤ B j ∧ Ahead A B i y ∧ Ahead B A j x :=
  ⟨a,b,p.right.tooth.push.ahead,p.left.tooth.push.ahead⟩

theorem Pair.align (p : Pair A B T U g r (j,x) (i,y)) (h : NoCross A B) :
    A i < A x ∨ B j < B y := by
  by_contra! e
  have k := p.cross e.1 e.2
  exact h x i y j k.1 k.2.1 k.2.2.1 k.2.2.2

end Erdos195.Winch

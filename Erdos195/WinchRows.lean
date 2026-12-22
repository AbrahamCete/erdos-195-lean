import Erdos195.WinchCross

/-!
# Every residue of every eligible mesh

Different primes above 23 mark disjoint step families. The residues
are prescribed on the source ray and determine the target residues.
-/

namespace Erdos195.Winch
open Erdos195.RayMerge

variable {B A : Ray} {z g T r j x : ℕ}

theorem install (h : r < g) :
    ∃ z, Span z g ∧ 25*(z+g+1) ≤ 51*g ∧ r ≡ z [MOD g] := by
  by_cases o : g ≤ 25*(r+1)
  · exact ⟨r,⟨by omega,by omega,o⟩,by omega,.refl _⟩
  exact ⟨r+g,⟨by omega,by omega,by omega⟩,by omega,
    (Nat.modEq_iff_dvd' (Nat.le_add_right r g)).mpr (by simp)⟩

/-- An eligible rank cut needs only the indicated initial interval. -/
def Open (B : Ray) (T g : ℕ) := ∀ j, 25*(j+1) ≤ 51*g → B j ≤ T

/-- Unlike a bounded-step witness, there is no upper bound on the
size of the smooth multiplier. -/
structure Row (B A : Ray) (T g r j x : ℕ) : Prop where
  tooth : Tooth B A j x
  old : B j ≤ T
  fresh : T < B (2*j+x+1)
  residue : r ≡ j [MOD g]
  route : Route g (x+j+1)
  scale : g ≤ 25*(j+1)

theorem row (a : Function.Injective A) (b : Function.Injective B)
    (c : Clean A) (w : Open B T g) (h : r < g) :
    ∃ j x, Row B A T g r j x := by
  obtain ⟨z,p,v,e⟩ := install h
  obtain ⟨j,x,k⟩ := contact a b c p (w _ (by omega)) (w _ v)
  have := p.right
  have := k.start
  exact ⟨j,x,k.tooth,k.old,k.fresh,e.trans ((Nat.modEq_iff_dvd' k.start).mpr k.track),
    k.route,by omega⟩

theorem Row.unique {h s : ℕ} (u : Row B A T g r j x) (v : Row B A T h s j x)
    (m : g.Coprime (Nat.factorial 26)) (n : h.Coprime (Nat.factorial 26))
    (l : r < g) (k : s < h) : g = h ∧ r = s := by
  have e := u.route.unique v.route m n
  subst h
  exact ⟨rfl,(u.residue.trans v.residue.symm).eq_of_lt_of_lt l k⟩

theorem Over.route {p : Point B A} {q : Point A B} (v : Over T p q) :
    Route p.step q.step := v.hook.route

theorem preserve {P : ℕ → Point B A} {Q : ℕ → Point A B} {U V : ℕ → ℕ}
    (h : ∀ n, Over (U n) (P n) (Q n) ∧ Over (V n) (Q n) (P (n+1)))
    (e : Route g (P 0).step) (i : ℕ) : Route g (P i).step ∧ Route g (Q i).step := by
  have o (n : ℕ) : Route g (P n).step := by
    induction n with
    | zero => exact e
    | succ n ih => exact (ih.trans (h n).1.route).trans (h n).2.route
  exact ⟨o i,(o i).trans (h i).1.route⟩

end Erdos195.Winch

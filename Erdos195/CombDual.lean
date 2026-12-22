import Erdos195.CombCover

/-!
# One set of holes serves both spatial orientations
-/

namespace Erdos195.Comb

variable {E F : ℕ → Prop} {R : ℕ}

/-- Reflect all four marks of each hook in the box. -/
theorem Cover.reverse (c : Cover E F R) :
    Cover (fun i => E (R-i)) (fun i => F (R-i)) R := by
  intro m
  obtain ⟨f,t,a,b,l,e,i,r,v⟩ := c (2*R+4+2*m)
  let g := R-(f+5*t)
  have w : g+f+5*t = R := by unfold g; omega
  refine ⟨g,t,a,by omega,?_,?_,?_,?_,?_⟩
  · rwa [show R-g = f+5*t by omega]
  · rwa [show R-(g+t) = f+4*t by omega]
  · rwa [show R-(g+4*t) = f+t by omega]
  · rwa [show R-(g+5*t) = f by omega]
  omega

/-- At every scale a marked hole supports a true turn, unless
a shot already points to one of the old marks. -/
theorem Cover.turn {A : RayMerge.Ray} {N : ℕ} (c : Cover E F R)
    (a : Function.Injective A)
    (h : ∀ x e, Band N R x → e ≤ R → E e → ¬ Ferry.Shot A x e) :
    ∃ x f, Band N R x ∧ f ≤ R ∧ F f ∧ Ferry.Turn A x f := by
  rcases c.contact a N with ⟨x,e,b,l,t,g⟩|r
  · exact False.elim (h x e b l t g)
  exact r

end Erdos195.Comb

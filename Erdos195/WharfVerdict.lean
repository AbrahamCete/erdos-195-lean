import Erdos195.WharfTax

/-! # A chronological decision forces a new radial inversion -/

namespace Erdos195.Wharf
open Finset Erdos195.RayMerge

variable {A B : Ray} {s t U V H : Finset ℕ} {R : ℕ → ℕ → Prop}
    {r x y : ℕ} {b : Bool}

def Early (A : Ray) (s : Finset ℕ) :=
  ∀ x ∈ s, ∀ y ∉ s, A x < A y

/-- At the landing side both steps are new, and the farther one
must be earlier than the nearer one. -/
def Back (A : Ray) (x y : ℕ) :=
  A x < A (site x y 1) ∧ A (site x y 1) < A (site x y 0)

/-- If b is true the inner site on B is later. If b is false the
outer site on A is later. -/
def Verdict (A B : Ray) (b : Bool) (x y : ℕ) :=
  if b then Back B y x else Back A x y

theorem back (a : Function.Injective A) (s0 : Early A s) (i : x ∈ s)
    (u : site x y 0 ∉ s) (v : site x y 1 ∉ s)
    (h : ¬ Ahead A B x y) : Back A x y := by
  refine ⟨s0 _ i _ v,lt_of_le_of_ne (le_of_not_gt fun q => h (Or.inl ?_)) (a.ne ?_)⟩
  · simpa [site,stride] using And.intro (s0 _ i _ u) q
  simp [site,stride]

theorem verdict (a : Function.Injective A) (b0 : Function.Injective B)
    (p : RayMerge.Path A B R) (u : Early A s) (v : Early B t)
    (i : x ∈ s) (j : y ∈ t) (f : Fresh s t U V H r x y)
    (w : 2 ≤ r) (z : Oriented R b x y) : Verdict A B b x y := by
  have c := f.2.2 0 (by omega)
  have d := f.2.2 1 (by omega)
  cases b
  · exact back a u i (fun h => c.1 (mem_union_left _ h))
      (fun h => d.1 (mem_union_left _ h)) (fun h => z (p.yes h))
  exact back b0 v j (fun h => c.2 (mem_union_left _ h))
    (fun h => d.2 (mem_union_left _ h)) (fun h => p.no h z)

theorem measured (x y : ℕ) :
    2*site x y 1 = 3*site x y 0 + (y+1) ∧
    2*site x y 0 = site x y 1 + x := by
  unfold site stride
  omega

theorem sector (a : y < x) :
    3*site x y 0 < 2*site x y 1 ∧ 3*site x y 1 ≤ 5*site x y 0 ∧
    5*site y x 0 < 3*site y x 1 ∧ site y x 1 ≤ 2*site y x 0 := by
  unfold site stride
  omega

theorem edge_inj :
    Function.Injective (fun w : ℕ × ℕ => (site w.1 w.2 0,site w.1 w.2 1)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simp only [Prod.mk.injEq,site,stride] at h
  exact Prod.ext (by dsimp;omega) (by dsimp;omega)

end Erdos195.Wharf

import Erdos195.CombHook

/-!
# An interlaced crossing test at independent cuts

The only assumption on A in the finite contact test is injectivity.
In particular the test tolerates internal fours on both rays. Only the
first sites on A have to lie between the proposed rank bounds.
-/

namespace Erdos195.Comb
open Erdos195.RayMerge Erdos195.Ferry

variable {A B : Ray} {E F : ℕ → Prop} {N R : ℕ}

theorem Cover.contact (c : Cover E F R) (a : Function.Injective A) (N : ℕ) :
    Contact A E F N R := by
  by_contra v
  let U := 3*N+2*R+2
  have i : (Finset.Icc N (3*U)).Nonempty :=
    ⟨N, Finset.mem_Icc.mpr ⟨le_rfl,by unfold U; omega⟩⟩
  obtain ⟨m,j,cap⟩ := Finset.exists_max_image _ A i
  obtain ⟨l,r⟩ := Finset.mem_Icc.mp j
  obtain ⟨f,t,h⟩ := c m
  have b := h.bound
  unfold U at r cap
  by_cases u : m < 3*N+2*R+2
  · have g := lift a v (show Band N R m from ⟨l,u.le⟩) (by omega) h.left
    exact g.not_ge (cap _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩))
  obtain ⟨z,e,k,g⟩ := h.pull a v (by omega) r
  exact g.not_ge (cap z (Finset.mem_Icc.mpr ⟨by omega,by omega⟩))

/-- The non-crossing escape is two inversions at exactly the same step. -/
def Match (A B : Ray) (F : ℕ → Prop) (N R : ℕ) : Prop :=
  ∃ x f, Band N R x ∧ f ≤ R ∧ F f ∧ Turn A x f ∧ Turn B f x

/-- Only formal demands, not a particular interleaving, are needed. -/
structure Bracket (A B : Ray) (E F : ℕ → Prop) (N R x x' y y' : ℕ) : Prop where
  enter : Ahead B A y x
  leave : Ahead A B x' y'
  low : ∀ u, Band N R u → A x ≤ A u
  high : ∀ u, Band N R u → A u ≤ A x'
  left : ∀ e, e ≤ R → E e → B e ≤ B y
  right : ∀ f, f ≤ R → F f → B y' ≤ B f

variable {x x' y y' : ℕ}

/-- An interlaced cover turns the two brackets into an actual
rectangle, unless a matched inversion occurs at a specified outer site. -/
theorem rectangle (c : Cover E F R) (a : Function.Injective A)
    (b : Function.Injective B) (t : Bracket A B E F N R x x' y y') :
    (∃ u e, Band N R u ∧ e ≤ R ∧ E e ∧ A x ≤ A u ∧ B e ≤ B y ∧
      Ahead A B u e ∧ Ahead B A y x) ∨
    (∃ u f, Band N R u ∧ f ≤ R ∧ F f ∧ A u ≤ A x' ∧ B y' ≤ B f ∧
      Ahead A B x' y' ∧ Ahead B A f u) ∨ Match A B F N R := by
  rcases c.contact a N with ⟨u,e,g,i,j,s⟩ | ⟨u,f,g,i,j,r⟩
  · exact .inl ⟨u,e,g,i,j,t.low u g,t.left e i j,s.ahead B,t.enter⟩
  rcases lt_or_gt_of_ne (b.ne (show f ≠ 2*f+u+1 by omega)) with z|z
  · exact .inr (.inl ⟨u,f,g,i,j,t.high u g,t.right f i j,t.leave,Push.ahead ⟨z,r⟩⟩)
  exact .inr (.inr ⟨u,f,g,i,j,r,z⟩)

theorem cross (c : Cover E F R) (a : Function.Injective A)
    (b : Function.Injective B) (t : Bracket A B E F N R x x' y y')
    (r : ∀ u f, Band N R u → f ≤ R → F f → B f < B (2*f+u+1)) :
    ¬ NoCross A B := by
  intro h
  rcases rectangle c a b t with ⟨_,_,_,_,_,v,k,g,s⟩ | ⟨_,_,_,_,_,v,k,g,s⟩ | ⟨u,f,g,i,j,_,v⟩
  · exact h _ _ _ _ v k g s
  · exact h _ _ _ _ v k g s
  · exact (r u f g i j).not_ge (le_of_lt v)

/-- In an arbitrary consistent merge, a strip between the two
anchor sets always produces a same-step matched inversion. -/
theorem matched {P : ℕ → ℕ → Prop} (c : Cover E F R) (a : Function.Injective A)
    (b : Function.Injective B) (h : RayMerge.Path A B P)
    (l : ∀ u e, Band N R u → e ≤ R → E e → ¬ P u e)
    (r : ∀ u f, Band N R u → f ≤ R → F f → P u f) :
    Match A B F N R := by
  rcases c.contact a N with ⟨u,e,g,i,j,s⟩ | ⟨u,f,g,i,j,k⟩
  · exact False.elim (l u e g i j (h.yes (s.ahead B)))
  refine ⟨u,f,g,i,j,k,lt_of_le_of_ne (le_of_not_gt ?_) (b.ne (by omega))⟩
  exact fun v => h.no (Push.ahead ⟨v,k⟩) (r u f g i j)

end Erdos195.Comb

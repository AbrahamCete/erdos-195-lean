import Erdos195.MirrorTriple

/-!
# Counting pairs according to their chronological midpoint

For a finite sample W of size n, each pair has an earlier endpoint x
and a later point y. It is paid if the reflection 2y−x also belongs
to W and precedes y. Otherwise it contributes to the deficit.
No pattern avoidance is assumed.
-/

open Finset

namespace Erdos195.Peak

def ordered (p : Ranking) (W : Finset ℤ) :=
  (W ×ˢ W).filter fun z => p z.1 < p z.2

def paid (p : Ranking) (W : Finset ℤ) :=
  (ordered p W).filter fun z => 2*z.2-z.1 ∈ Mirror.earlier p W z.2

def deficit (p : Ranking) (W : Finset ℤ) := ordered p W \ paid p W

def distinct (W : Finset ℤ) :=
  (W ×ˢ W).filter fun z => z.1 ≠ z.2

variable {p : Ranking} {S T W : Finset ℤ} {x y : ℤ}

theorem mem_ordered : (x,y) ∈ ordered p W ↔ x ∈ W ∧ y ∈ W ∧ p x < p y := by
  simp only [ordered,mem_filter,mem_product,and_assoc]

theorem mem_paid : (x,y) ∈ paid p W ↔
    x ∈ W ∧ y ∈ W ∧ p x < p y ∧ 2*y-x ∈ W ∧ p (2*y-x) < p y := by
  simp only [paid,mem_filter,mem_ordered,Mirror.mem_earlier,and_assoc]

theorem mem_deficit : (x,y) ∈ deficit p W ↔
    x ∈ W ∧ y ∈ W ∧ p x < p y ∧ ¬(2*y-x ∈ W ∧ p (2*y-x) < p y) := by
  simp only [deficit,mem_sdiff,mem_ordered,mem_paid]
  tauto

theorem mem_distinct : (x,y) ∈ distinct W ↔ x ∈ W ∧ y ∈ W ∧ x ≠ y := by
  simp only [distinct,mem_product,mem_filter,and_assoc]

theorem distinct_size (W : Finset ℤ) : #(distinct W)+#W = #W^2 := by
  let D := W.image (fun x => (x,x))
  have hd : #D = #W := card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
  have he : distinct W = (W ×ˢ W) \ D := by
    ext ⟨x,y⟩
    simp only [mem_distinct,mem_sdiff,mem_product,D,mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨hx,hy,hne⟩
      exact ⟨⟨hx,hy⟩,fun ⟨_,_,h1,h2⟩ => hne (h1.symm.trans h2)⟩
    · rintro ⟨⟨hx,hy⟩,h⟩
      exact ⟨hx,hy,fun hh => h ⟨x,hx,rfl,hh⟩⟩
  have sub : D ⊆ W ×ˢ W := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨hx,hx⟩
  have := card_sdiff_add_card_eq_card sub
  rw [← he,hd,card_product,← sq] at this
  exact this

theorem measured (hp : Function.Injective p) (W : Finset ℤ) :
    2*#(ordered p W)+#W = #W^2 := by
  let D := ordered p W
  let R := D.image Prod.swap
  have hr : #R = #D := card_image_of_injective _ Prod.swap_injective
  have rev (x y : ℤ) : (x,y) ∈ R ↔ (y,x) ∈ D := by
    constructor
    · intro h
      obtain ⟨z,hz,he⟩ := mem_image.mp h
      rw [show (y,x) = z by simpa using (congrArg Prod.swap he).symm]
      exact hz
    · intro h
      exact mem_image.mpr ⟨(y,x),h,rfl⟩
  have he : distinct W = D ∪ R := by
    ext ⟨x,y⟩
    rw [mem_distinct,mem_union,rev]
    unfold D
    rw [mem_ordered,mem_ordered]
    constructor
    · rintro ⟨hx,hy,hne⟩
      rcases (hp.ne hne).lt_or_gt with h | h
      · exact Or.inl ⟨hx,hy,h⟩
      · exact Or.inr ⟨hy,hx,h⟩
    · rintro (⟨hx,hy,h⟩|⟨hy,hx,h⟩)
      · exact ⟨hx,hy,fun he => h.ne (congrArg p he)⟩
      · exact ⟨hx,hy,fun he => h.ne (congrArg p he.symm)⟩
  have hd : Disjoint D R := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ hx hy
    exact (mem_ordered.mp hx).2.2.not_ge (mem_ordered.mp ((rev x y).mp hy)).2.2.le
  have h := distinct_size W
  rw [he,card_union_of_disjoint hd,hr,← two_mul] at h
  exact h

theorem account (hp : Function.Injective p) (W : Finset ℤ) :
    2*#(deficit p W)+2*#(paid p W)+#W = #W^2 := by
  have hd : paid p W ⊆ ordered p W := filter_subset _ _
  have := card_sdiff_add_card_eq_card hd
  have := measured hp W
  unfold deficit
  omega

end Erdos195.Peak

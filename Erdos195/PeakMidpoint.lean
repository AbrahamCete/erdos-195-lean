import Erdos195.PeakColors

/-!
# Four midpoint tests cannot all succeed

A paid pair (x,b) corresponds to the ordered endpoints (x,2b−x)
of a triple with its midpoint last. For a pair of distance divisible
by four, test the midpoint, the two halves, and the middle half.
The last test contradicts the preceding two successes.
-/

open Finset

namespace Erdos195.Peak

def ends (p : Ranking) (W : Finset ℤ) :=
  (paid p W).image fun z => (z.1,2*z.2-z.1)

def spoiled (p : Ranking) (W : Finset ℤ) :=
  same W 1 \ ends p W

variable {p : Ranking} {W : Finset ℤ} {x y : ℤ}

theorem mem_ends : (x,y) ∈ ends p W ↔ x ∈ W ∧ y ∈ W ∧
    ∃ b ∈ W, x+y = 2*b ∧ p x < p b ∧ p y < p b := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hp,he⟩ := mem_image.mp h
    change (a,2*b-a) = (x,y) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨ha,hb,hc,hd,he⟩ := mem_paid.mp hp
    exact ⟨ha,hd,b,hb,by omega,hc,he⟩
  · rintro ⟨hx,hy,b,hb,h,h1,h2⟩
    rw [show y = 2*b-x by omega] at hy h2 ⊢
    exact mem_image.mpr ⟨(x,b),mem_paid.mpr ⟨hx,hb,h1,hy,h2⟩,rfl⟩

theorem ends_account (p : Ranking) (W : Finset ℤ) :
    #(spoiled p W)+#(paid p W) = #(same W 1) := by
  have hh : #(ends p W) = #(paid p W) := by
    apply card_image_of_injective
    rintro ⟨x,b⟩ ⟨u,v⟩ he
    change (x,2*b-x) = (u,2*v-u) at he
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    exact Prod.ext h1 (by change b = v;omega)
  have sub : ends p W ⊆ same W 1 := by
    rintro ⟨x,y⟩ hz
    obtain ⟨hx,hy,b,_,he,hp,_⟩ := mem_ends.mp hz
    have := (show x ≠ b from fun h => hp.ne (congrArg p h))
    exact mem_same.mpr ⟨hx,hy,by omega,by rw [bit_one,bit_one];omega⟩
  rw [← hh]
  exact card_sdiff_add_card_eq_card sub

private theorem test (p : Ranking) (hx : x ∈ W) (hy : y ∈ W) (hne : x ≠ y)
    (he : x%2 = y%2) :
    (x,y) ∈ spoiled p W ∨ ∃ b ∈ W, x+y = 2*b ∧ p x < p b ∧ p y < p b := by
  by_cases h : (x,y) ∈ ends p W
  · exact Or.inr (mem_ends.mp h).2.2
  · exact Or.inl (mem_sdiff.mpr ⟨mem_same.mpr ⟨hx,hy,hne,by rwa [bit_one,bit_one]⟩,h⟩)

theorem four_tests (p : Ranking) (W : Finset ℤ) :
    #(fine W) ≤ 4*#(spoiled p W) := by
  let T := spoiled p W
  let L := T.image fun z => (z.1,2*z.2-z.1)
  let R := T.image fun z => (2*z.1-z.2,z.2)
  let C := T.image fun z => (2*z.1-(z.1+z.2)/2,2*z.2-(z.1+z.2)/2)
  have sub : fine W ⊆ T ∪ L ∪ R ∪ C := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,hne,he⟩ := fine_info h
    rcases test p hx hy hne (by omega) with hh | ⟨b,hb,hxy,_,_⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hh))
    rcases test p hx hb (by omega) (by omega) with hh | ⟨u,hu,hu',_,hbu⟩
    · exact mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_image.mpr ⟨(x,b),hh,
          show (x,2*b-x) = (x,y) by rw [show 2*b-x = y by omega]⟩)))
    rcases test p hb hy (by omega) (by omega) with hh | ⟨v,hv,hv',_,_⟩
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(b,y),hh,
        show (2*b-y,y) = (x,y) by rw [show 2*b-y = x by omega]⟩))
    rcases test p hu hv (by omega) (by omega) with hh | ⟨a,_,ha,hua,_⟩
    · apply mem_union_right
      refine mem_image.mpr ⟨(u,v),hh,?_⟩
      change (2*u-(u+v)/2,2*v-(u+v)/2) = (x,y)
      exact Prod.ext (by change 2*u-(u+v)/2 = x;omega)
        (by change 2*v-(u+v)/2 = y;omega)
    · rw [show a = b by omega] at hua
      exact False.elim (hbu.not_ge hua.le)
  have hl : #L ≤ #T := card_image_le
  have hr : #R ≤ #T := card_image_le
  have hc : #C ≤ #T := card_image_le
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le (T ∪ L) R
  have := card_union_le T L
  change #(fine W) ≤ 4*#T
  omega

end Erdos195.Peak

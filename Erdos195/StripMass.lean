import Erdos195.StripSplit

/-!
# Quadratic reflection loss in every late block

Take 24q consecutive arrivals after at least 13q previous ones.
At the first dyadic depth at which each class has at most 18q of
the arrivals, use either a cut between the two populous children,
or the complement of the dominant child. The bound tolerates an
arbitrary deletion of q centres.
-/

open Finset

namespace Erdos195.Strip

variable {p : Ranking} {U V X Y W R : Finset ℤ} {q : ℕ}

private theorem populous (hp : Function.Injective p)
    (hw : W = X ∪ Y) (he : Before p X Y) (hf : Fork W U V)
    (hq : 0 < q) (hu : 4*q ≤ #(Y ∩ U)) (hv : 4*q ≤ #(Y ∩ V))
    (hr : #R ≤ q) :
    q^2 ≤ weight p W (Y \ R) := by
  obtain ⟨t,h⟩ := cut hp hu hv
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact child hw he hf.left hf.sep hf.closed hq h1 h2 hr
  · exact child hw he hf.right hf.sep.symm hf.swap.closed hq h1 h2 hr

private theorem dominant (hw : W = X ∪ Y) (he : Before p X Y)
    (hf : Fork W U V) (hx : 13*q ≤ #X) (hy : #Y = 24*q)
    (hu : 14*q < #(Y ∩ U)) (hu' : #(Y ∩ U) ≤ 18*q)
    (hv : #(Y ∩ V) < 4*q) (hr : #R ≤ q) :
    q^2 ≤ weight p W (Y \ R) := by
  have sub : X ⊆ W := by rw [hw];exact subset_union_left
  have sub' : Y ⊆ W := by rw [hw];exact subset_union_right
  have bound : #(W \ U) ≤ #(X \ U)+#(Y \ U) := by
    rw [hw,union_sdiff_distrib]
    exact card_union_le _ _
  have := card_sdiff_add_card_inter Y U
  rcases le_or_gt q #(X \ U) with h|h
  · refine robust (H := Y ∩ U) (T := W \ U) (A := X \ U)
      (sdiff_subset.trans sub) (he.sub sdiff_subset inter_subset_left) inter_subset_left
      ?_ h (by omega) (by omega) hr
    intro a ha b hb
    obtain ⟨ha1,ha2⟩ := mem_sdiff.mp ha
    exact hf.outer a (mem_sdiff.mpr ⟨sub ha1,ha2⟩) b (mem_inter.mp hb).2
  · have := card_sdiff_add_card_inter X U
    have := card_sdiff_add_card_inter Y (U ∪ V)
    have := hf.size Y
    refine robust (H := Y \ (U ∪ V)) (T := W \ U) (A := X ∩ U)
      (inter_subset_left.trans sub) (he.sub inter_subset_left sdiff_subset) sdiff_subset
      ?_ (by omega) (by omega) (by omega) hr
    intro a ha b hb
    obtain ⟨hb1,hb2⟩ := mem_sdiff.mp hb
    exact hf.far a (mem_inter.mp ha).2 b (mem_sdiff.mpr ⟨sub' hb1,hb2⟩)

/-- No four- or three-avoidance hypothesis. The sample need not fill
a spatial interval, and time gaps in its ordering are harmless. -/
theorem mass (hp : Function.Injective p) (hw : W = X ∪ Y) (he : Before p X Y)
    (hx : 13*q ≤ #X) (hy : #Y = 24*q) (hr : #R ≤ q) :
    q^2 ≤ weight p W (Y \ R) := by
  by_cases hq : q = 0
  · simp [hq]
  have sub : Y ⊆ W := by rw [hw];exact subset_union_right
  obtain ⟨U,V,hf,hs,hu,hh⟩ := split sub (by omega : 0 < 18*q) (by omega)
  rcases le_or_gt (4*q) #(Y ∩ V) with hv | hv
  · exact populous hp hw he hf (by omega) (hv.trans hs) hv hr
  · exact dominant hw he hf hx hy (by omega) hu hv hr

end Erdos195.Strip

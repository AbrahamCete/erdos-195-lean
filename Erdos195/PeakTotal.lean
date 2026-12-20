import Erdos195.PeakQuadratic
import Erdos195.MirrorLinear

/-! # Quadratically many ordered triples before every centre deadline -/

open Finset

namespace Erdos195.Peak

open Mirror

variable {p : Ranking} {x y : ℤ} {N : ℕ}

theorem mem_history {hp : Function.Injective p} :
    (x,y) ∈ deficit p (old hp N) ↔ y ∈ old hp N ∧ x ∈ starts hp y := by
  rw [mem_deficit,mem_starts,mem_old,mem_old,mem_old]
  constructor
  · rintro ⟨_,hy,he,h⟩
    have ne : p (2*y-x) ≠ p y := hp.ne (by
      intro hh
      exact he.ne (congrArg p (by omega)))
    exact ⟨hy,he,by omega⟩
  · rintro ⟨hy,he,hh⟩
    exact ⟨he.trans hy,hy,he,by omega⟩

theorem count (hp : Function.Injective p) (N : ℕ) :
    #(deficit p (old hp N)) = ∑ b ∈ old hp N, #(starts hp b) := by
  let F (b : ℤ) := (starts hp b).image fun a => (a,b)
  have he : deficit p (old hp N) = (old hp N).biUnion F := by
    ext ⟨x,y⟩
    rw [mem_history,mem_biUnion]
    constructor
    · exact fun h => ⟨y,h.1,mem_image.mpr ⟨x,h.2,rfl⟩⟩
    · rintro ⟨b,hb,h⟩
      obtain ⟨a,ha,hh⟩ := mem_image.mp h
      change (a,b) = (x,y) at hh
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
      exact ⟨hb,ha⟩
  have hd : (↑(old hp N) : Set ℤ).PairwiseDisjoint F := by
    intro b _ c _ hne
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    obtain ⟨u,_,hh⟩ := mem_image.mp hz'
    exact hne (Prod.mk.inj hh).2.symm
  rw [he,card_biUnion hd]
  exact sum_congr rfl fun b _ => card_image_of_injective _ fun _ _ he => (Prod.mk.inj he).1

theorem prefix_eq (f : ℕ ≃ ℤ) (N : ℕ) :
    old f.symm.injective N = (range N).image f := by
  ext x
  rw [mem_old,mem_image]
  constructor
  · exact fun h => ⟨f.symm x,mem_range.mpr h,f.apply_symm_apply x⟩
  · rintro ⟨i,hi,rfl⟩
    rw [f.symm_apply_apply]
    exact mem_range.mp hi

/-- Every permutation of all integers has at least N(N−1)/90 ordered
triples whose first two terms are visited before time N. The final
visit may have arbitrarily large rank. -/
theorem mass (f : ℕ ≃ ℤ) (N : ℕ) :
    N*(N-1) ≤ 90*(∑ i ∈ range N, #(starts f.symm.injective (f i))) := by
  have hh := quadratic f.symm.injective (old f.symm.injective N)
  rw [count,prefix_eq,card_image_of_injective _ f.injective,card_range,
    sum_image f.injective.injOn] at hh
  exact hh

end Erdos195.Peak

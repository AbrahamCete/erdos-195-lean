import Erdos195.EventPower

/-! # Two-sided displacement bound from an arbitrary nonempty seed set -/

open Finset

namespace Erdos195.Event

variable {p : Ranking} {W H E : Finset ℤ} {d : ℤ → ℤ} {j N : ℕ}

theorem choose_sign (hd : ∀ t ∈ H, d t ≠ 0) :
    ∃ (σ : ℤ) (J : Finset ℤ), σ*σ = 1 ∧ J ⊆ H ∧ #H ≤ 2*#J ∧
      ∀ t ∈ J, 0 < σ*d t := by
  let J := H.filter (fun t => 0 < d t)
  have sub : J ⊆ H := filter_subset _ _
  by_cases hh : #H ≤ 2*#J
  · exact ⟨1,J,by decide,sub,hh,fun _ ht => by rw [one_mul];exact (mem_filter.mp ht).2⟩
  · refine ⟨-1,H \ J,by decide,sdiff_subset,?_,?_⟩
    · have := card_sdiff_add_card_eq_card sub
      omega
    · intro t ht
      obtain ⟨ht1,ht2⟩ := mem_sdiff.mp ht
      have h : ¬ 0 < d t := fun h => ht2 (mem_filter.mpr ⟨ht1,h⟩)
      have := hd t ht1
      omega

/-- Only the number of points of W *outside* E enters the estimate. -/
theorem Moves.signed (h : Moves p W H 1 d) (hp : Function.Injective p)
    (h4 : Valid p W H) (hd : ∀ t ∈ H, d t ≠ 0)
    (hE : E.Nonempty) (sub : E ⊆ W) (he : ∀ x ∈ E, ∀ t ∈ H, p x < p t)
    (hn : #(W \ E) ≤ N) (hn' : N ≤ 3^j) :
    #H^2 ≤ 16*2^j*N := by
  obtain ⟨σ,J,hs,hJ,hj,hpos⟩ := choose_sign hd
  obtain ⟨x,hx,hend⟩ := exists_max_image E (fun y => σ*y) hE
  have move : Moves p W J σ (fun t => σ*d t) := by
    intro t ht y hy hh
    simpa only [← mul_assoc,hs] using h.restrict hJ t ht y hy hh
  have hh := move.power hp (h4.sub Subset.rfl hJ) (by intro he;rw [he] at hs;omega)
    hpos (sub hx) (fun t ht => he x hx t (hJ ht)) hend hn hn'
  nlinarith only [Nat.pow_le_pow_left hj 2,hh]

end Erdos195.Event

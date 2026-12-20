import Erdos195.EventMove

/-! # Power savings for arbitrary ordered one-sided displacements -/

open Finset

namespace Erdos195.Event

open Runs

variable {p : Ranking} {W H E : Finset ℤ} {σ x d : ℤ} {g : ℤ → ℤ} {j N : ℕ}

private theorem first_gap (hx : x ∈ W) (hend : ∀ y ∈ E, σ*y ≤ σ*x)
    (hd : 0 < σ*d) :
    ∃ n : ℕ, n ≤ #(W \ E) ∧ (∀ i : ℕ, i ≤ n → x+d*i ∈ W) ∧ x+d*n+d ∉ W := by
  have hn : d ≠ 0 := by intro he;simp [he] at hd
  obtain ⟨e,he,t,_,hx',h⟩ := reaches hn hx
  have chain (i : ℕ) (hi : i ≤ t) : x+d*i ∈ W := by
    rw [hx',show e-d*(t:ℤ)+d*i = e+d*((i:ℤ)-t) by ring]
    exact h _ (by omega) (by omega)
  refine ⟨t,?_,chain,?_⟩
  · rw [← card_range t]
    apply card_le_card_of_injOn (fun i : ℕ => x+d*((i:ℤ)+1))
    · intro i hi
      have hh := mem_range.mp hi
      refine mem_sdiff.mpr ⟨by simpa using chain (i+1) (by omega),?_⟩
      intro hh'
      have := hend _ hh'
      have := mul_pos hd (show 0 < (i:ℤ)+1 by omega)
      linarith
    · intro i _ k _ he
      have := mul_left_cancel₀ hn (add_left_cancel he)
      omega
  · rw [hx',sub_add_cancel]
    exact (mem_rim.mp he).2

/-- A common displacement cannot occur at a linear fraction of the
thresholds: count the levels reached at the last point before a hole. -/
theorem Moves.repeats (h : Moves p W H σ g) (hp : Function.Injective p)
    (h4 : Valid p W H) (hd : 0 < σ*d) (same : ∀ t ∈ H, σ*g t = d)
    (hx : x ∈ W) (he : ∀ t ∈ H, p x < p t) (hend : ∀ y ∈ E, σ*y ≤ σ*x)
    (hn : #(W \ E) ≤ 3^j) :
    #H ≤ 2*2^j := by
  obtain ⟨n,hs,hh,hg⟩ := first_gap hx hend hd
  have hi : level p H x = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨ht1,ht2⟩ := mem_past.mp ht
    exact (he t ht1).not_ge ht2
  have hf : #H ≤ level p H (x+d*n) := by
    apply card_le_card
    intro t ht
    refine mem_past.mpr ⟨ht,le_of_not_gt (fun hl => ?_)⟩
    have hh' := (h t ht _ (hh n le_rfl) hl).1
    rw [same t ht] at hh'
    exact hg hh'
  have slow : Climb.Slow (level p H) W x d n :=
    ⟨fun i hi => h.unit hp same (hh i hi.le),hh⟩
  have := Climb.bound (level_free h4) slow (hs.trans hn)
  omega

/-- The gap to the power 2^j in the cost for a single repeated displacement
survives allowing an arbitrary fresh positive magnitude at each stage. -/
theorem Moves.power (h : Moves p W H σ g) (hp : Function.Injective p)
    (h4 : Valid p W H) (hs : σ ≠ 0) (hg : ∀ t ∈ H, 0 < g t)
    (hx : x ∈ W) (he : ∀ t ∈ H, p x < p t) (hend : ∀ y ∈ E, σ*y ≤ σ*x)
    (hn : #(W \ E) ≤ N) (hn' : N ≤ 3^j) :
    #H^2 ≤ 4*2^j*N := by
  have hm (v : ℤ) (hv : v ∈ H.image g) :
      #(H.filter fun t => g t = v) ≤ 2*2^j := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have sub := filter_subset (fun t => g t = g i) H
    have hh : 0 < σ*(σ*g i) := by
      rw [← mul_assoc]
      exact mul_pos (mul_self_pos.mpr hs) (hg _ hi)
    exact (h.restrict sub).repeats hp (h4.sub Subset.rfl sub) hh
      (fun t ht => by rw [(mem_filter.mp ht).2]) hx (fun t ht => he t (sub ht))
      hend (hn.trans hn')
  have hh := square hg hm
  have hsum := (h.pay hp hs hg hx he hend).trans (Nat.add_le_add_right hn _)
  have := hh.trans (Nat.mul_le_mul_left _ hsum)
  nlinarith only [this]

end Erdos195.Event

import Erdos195.SwellBlock
import Erdos195.SpanArch

/-! # Reading a mark without hitting the desired count exactly -/

namespace Erdos195.Swell
open Span Finset

variable {p : Clock} {m n i u a s b t : ℤ}

private theorem next (hp : Function.Injective p) (h : wt (early p m i u) < m) :
    ∃ v, wt (early p m i v) = wt (early p m i u)+1 := by
  let B := row m \ early p m i u
  have hm := wt_nonneg (early p m i u)
  have he : 0 < wt B := by rw [wt_diff (early_sub _ _ _ _),wt_row (by omega)];omega
  obtain ⟨x,hx,hmin⟩ := B.exists_min_image (fun x => p (i*m+x)) (wt_exists he)
  obtain ⟨hr,ht⟩ := mem_sdiff.mp hx
  have hy : early p m i (p (i*m+x)+1) = insert x (early p m i u) := by
    ext y
    rw [mem_insert]
    constructor
    · intro h
      by_cases hy : y ∈ early p m i u
      · exact .inr hy
      obtain ⟨h₁,h₂⟩ := mem_early.mp h
      have := hmin y (mem_sdiff.mpr ⟨h₁,hy⟩)
      exact .inl (add_left_cancel (hp (show p (i*m+y) = p (i*m+x) by omega)))
    · rintro (rfl|hy)
      · exact mem_early.mpr ⟨hr,by omega⟩
      obtain ⟨h₁,h₂⟩ := mem_early.mp hy
      have := (mem_new hr).mp ht
      exact mem_early.mpr ⟨h₁,by omega⟩
  exact ⟨_,by rw [hy,wt,wt,card_insert_of_notMem ht];simp⟩

theorem read (hp : Function.Injective p) (hm : 0 < m) (ha : 0 ≤ a) (hu : a ≤ m) (i : ℤ) :
    ∃ u, wt (early p m i u) = a := by
  lift a to ℕ using ha
  induction a with
  | zero =>
    have hh := wt_row hm.le
    obtain ⟨x,_,h⟩ := (row m).exists_min_image (fun x => p (i*m+x))
      (wt_exists (by omega))
    have he : early p m i (p (i*m+x)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      exact (not_lt.mpr (h y (early_sub _ _ _ _ hy))) (mem_early.mp hy).2
    exact ⟨_,by rw [he,wt_empty,Int.natCast_zero]⟩
  | succ a ih =>
    obtain ⟨u,h⟩ := ih (by omega)
    obtain ⟨v,hv⟩ := next hp (show wt (early p m i u) < m by omega)
    exact ⟨v,by omega⟩

theorem Regular.seat {precision : ℤ} (g : Regular p m i) (hp : Function.Injective p)
    (hw : m = 4096*s) (hs : 0 < s) (hi : 0 ≤ i) (hn : i ≤ n)
    (hb : 0 ≤ b) (hb' : b ≤ 4096) (he : precision*|wt (early p m i t) - b*s| < s) :
    ∃ u, Seat p m n t s (Regular p m) b i u precision := by
  obtain ⟨u,hu⟩ := read hp (show 0 < m by omega) (mul_nonneg hb hs.le)
    ((mul_le_mul_of_nonneg_right hb' hs.le).trans hw.ge) i
  refine ⟨u,hi,hn,g,hu,he,?_⟩
  intro d l hd hl hv hdv
  have hm : m = d*(l*s) := by rw [←mul_assoc,hv,hw]
  have hc : d ≤ Q := (le_mul_of_one_le_right hd.pos.le (show 1 ≤ l from hl)).trans
    (by rw [hv];decide)
  exact (g.pure ⟨hd,⟨_,hm⟩⟩ hc u).all (early_sub _ _ _ _) hd.pos (mul_pos hl hs)
    hm (by rw [hu];exact mul_dvd_mul_right hdv _)

end Erdos195.Swell

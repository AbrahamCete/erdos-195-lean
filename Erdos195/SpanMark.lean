import Erdos195.SpanRapid

/-! # Nested marks at nearby levels of the counter -/

namespace Erdos195.Span.Rapid
open Finset

variable (w : Rapid)

noncomputable def tick (b : ℤ) :=
  if h : 0 ≤ b ∧ b ≤ 4096 then (w.charts b h.1 h.2).choose else 0

noncomputable def limit (b : ℤ) :=
  if h : 0 ≤ b ∧ b ≤ 4096 then (w.charts b h.1 h.2).choose_spec.choose else 0

noncomputable def mark (b : ℤ) := early w.p w.m (w.tick b) (w.limit b)

variable {a b d l i k : ℤ}

theorem tick_ok (h : 0 ≤ b) (h' : b ≤ 4096) :
    Seat w.p w.m w.n w.t w.s w.good b (w.tick b) (w.limit b) := by
  unfold tick limit
  simp only [dite_eq_left (show 0 ≤ b ∧ b ≤ 4096 from ⟨h,h'⟩)]
  exact (w.charts b h h').choose_spec.choose_spec

theorem mark_wt (h : 0 ≤ b) (h' : b ≤ 4096) : wt (w.mark b) = b*w.s :=
  (w.tick_ok h h').count

theorem mark_sub (b : ℤ) : w.mark b ⊆ row w.m := early_sub _ _ _ _

theorem whole (hb : 0 ≤ b) (hb' : b ≤ 4096) (hd : Dy d) (hl : 0 < l)
    (hu : d*l = 4096) (ha : l ∣ b) : Whole w.m d (w.mark b) :=
  (w.tick_ok hb hb').whole hd hl hu ha

theorem fine (h : 0 ≤ b) (h' : b ≤ 4096) : Whole w.m 4096 (w.mark b) :=
  w.whole h h' ⟨12,by decide⟩ (by decide : (0:ℤ) < 1) (by decide) (one_dvd _)

structure Near (A : Bits) (i : ℤ) : Prop where
  lo : 0 ≤ i
  hi : i ≤ w.n
  good : w.good i
  miss : 16*wt (A \ w.cut i) < w.s
  extra : 16*wt (w.cut i \ A) < w.s

theorem near_mark (h : 0 ≤ b) (h' : b ≤ 4096) : w.Near (w.mark b) (w.tick b) := by
  have v := w.tick_ok h h'
  have he := v.near
  rw [←v.count] at he
  change 16*|wt (w.cut (w.tick b))-wt (w.mark b)| < w.s at he
  have ha := w.large
  have hm : w.mark b ⊆ w.cut (w.tick b) ∨ w.cut (w.tick b) ⊆ w.mark b := by
    rcases le_total (w.limit b) w.t with ht|ht
    · exact .inl fun _ hx => mem_early.mpr ⟨(mem_early.mp hx).1,((mem_early.mp hx).2.trans_le ht)⟩
    · exact .inr fun _ hx => mem_early.mpr ⟨(mem_early.mp hx).1,((mem_early.mp hx).2.trans_le ht)⟩
  have := wt_shift (w.mark b) (w.cut (w.tick b))
  rw [abs_eq_max_neg] at he
  rcases hm with hs|hs
  · have := wt_diff hs
    refine ⟨v.lo,v.hi,v.good,?_,by omega⟩
    rw [sdiff_eq_empty_iff_subset.mpr hs,wt_empty];omega
  · have := wt_diff hs
    refine ⟨v.lo,v.hi,v.good,by omega,?_⟩
    rw [sdiff_eq_empty_iff_subset.mpr hs,wt_empty];omega

theorem near_cut (hi : 0 ≤ i) (hu : i ≤ w.n) (hg : w.good i) : w.Near (w.cut i) i :=
  ⟨hi,hu,hg,by simp [w.large],by simp [w.large]⟩

private theorem carry {A B : Bits} (ha : w.Near A i) (hb : w.Near B k) (hik : i ≤ k) :
    4*wt (A \ B) < w.s := by
  have ht := w.loss i k ha.lo hik hb.hi ha.good hb.good
  change 16*wt (w.cut i \ w.cut k) < w.s at ht
  have h₁ := ha.miss
  have h₂ := hb.extra
  have h₃ : wt (A \ B) ≤ wt (w.cut i \ B) + wt (A \ w.cut i) := wt_jump _ _ _
  have h₄ : wt (w.cut i \ B) ≤ wt (w.cut k \ B) + wt (w.cut i \ w.cut k) := wt_jump _ _ _
  have := w.large
  omega

theorem contain {A B : Bits} (ha : w.Near A i) (hb : w.Near B k)
    (h : w.s ≤ 2*(wt B - wt A)) : 4*wt (A \ B) < w.s := by
  apply w.carry ha hb
  by_contra! hh
  have := w.carry hb ha hh.le
  have := wt_inc A B
  have := w.large
  omega

theorem nested (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 4096) :
    w.mark a ⊆ w.mark b := by
  rcases hab.eq_or_lt with rfl|h
  · exact Subset.rfl
  have hl := w.contain (w.near_mark ha (hab.trans hb)) (w.near_mark (ha.trans hab) hb) (by
    rw [w.mark_wt ha (hab.trans hb),w.mark_wt (ha.trans hab) hb]
    have := mul_le_mul_of_nonneg_right (show a+1 ≤ b by omega) w.large.le
    rw [add_mul,one_mul] at this
    have := w.large
    omega)
  intro x hx
  by_contra hn
  have hh := (w.fine ha (hab.trans hb)).diff (w.fine (ha.trans hab) hb) (w.mark_sub _)
  have := wt_mono (hh x (mem_sdiff.mpr ⟨hx,hn⟩))
  rw [cell_wt (by decide) w.large.le w.width] at this
  have := w.large
  omega

end Erdos195.Span.Rapid

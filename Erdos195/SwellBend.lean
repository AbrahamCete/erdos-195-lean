import Erdos195.SwellLink

/-! # Two parities of test edges leave at most three eighths uncontrolled -/

namespace Erdos195.Swell
open Erdos195.Span Flare Finset

/-- Exceptional points are at least sixteen sites apart on this slice. -/
def Restricted (A : Bits) (s q a : ℤ) := ∀ u ∈ A, ∀ v ∈ A,
  Opp q a (s+u) → Opp q a (s+v) → u < v → v-u < 16 → False

variable {p : Ranking} {A : Bits} {m i l u v q a b s t : ℤ}

private theorem restricted_wt (hm : m=16*l) (hl : 0 ≤ l) (ha : A ⊆ row m)
    (h : Restricted A s q a) :
    ∃ B : Bits, wt B ≤ l ∧ ∀ u ∈ A, Opp q a (s+u) → u ∈ B := by
  classical
  let B := A.filter fun x => Opp q a (s+x)
  have no {u v : ℤ} (hu : u ∈ B) (hv : v ∈ B) (he : u/16=v/16) (hl : u<v) : False := by
    obtain ⟨hu,hu'⟩ := mem_filter.mp hu
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    exact h u hu v hv hu' hv' hl (by omega)
  have hw : B.card ≤ (row l).card := by
    apply card_le_card_of_injOn (fun u => u/16)
    · intro u hu
      have hh := mem_row.mp (ha (mem_filter.mp hu).1)
      change u/16 ∈ row l
      exact mem_row.mpr ⟨by omega,by omega⟩
    intro u hu v hv e
    exact le_antisymm (not_lt.mp (no hv hu (Eq.symm e))) (not_lt.mp (no hu hv e))
  refine ⟨B,?_,fun u hu ho => mem_filter.mpr ⟨hu,ho⟩⟩
  rw [←wt_row hl];unfold wt;exact_mod_cast hw

private theorem leftover (he : b%2=a%2)
    (hu : ¬Opp 1 a (s+u)) (hv : ¬Opp 2 b (s+u)) : u%4=(b-s)%4 := by
  have h₁ : (s+u-a)%2 ≠ 1 := fun e => hu ⟨s+u-a,e,by omega⟩
  by_contra hn
  exact hv ⟨(s+u-b)/2,by omega,by omega⟩

theorem portion (hw : m=Q*l) (hl : 0 < l) (ha : A ⊆ row m)
    (he : b%2=a%2) (h₁ : Restricted A s 1 a) (h₂ : Restricted A s 2 b) :
    8*wt A ≤ 3*m := by
  have hm : m=16*(m/16) := by unfold Q at *;omega
  have hm' : m=4*(m/4) := by omega
  obtain ⟨B,hb,hs⟩ := restricted_wt hm (by unfold Q at *;omega) ha h₁
  obtain ⟨C,hc,ht⟩ := restricted_wt hm (by unfold Q at *;omega) ha h₂
  have hg : A ⊆ B ∪ C ∪ cell m 4 (b-s) := by
    intro u hu
    by_cases h : Opp 1 a (s+u)
    · exact mem_union_left _ (mem_union_left _ (hs _ hu h))
    by_cases h' : Opp 2 b (s+u)
    · exact mem_union_left _ (mem_union_right _ (ht _ hu h'))
    exact mem_union_right _ (mem_cell.mpr ⟨ha hu,leftover he h h'⟩)
  have := (wt_mono hg).trans (wt_union _ _)
  rw [cell_wt (by decide) (by unfold Q at *;omega) hm'] at this
  have := wt_union B C
  omega

theorem Purse.front (w : Purse p m) (hw : m=Q*l) (hl : 0 < l)
    (h : ∀ a : ℤ, 0 ≤ a → a < 8 → t ≤ p a)
    (hs : 8 ≤ i*m) (hu : i*m+m ≤ 16*start*m) :
    8*wt (early (stamp p) m i t) ≤ 3*m := by
  obtain ⟨a,ha,ha',h₁⟩ : ∃ a : ℤ, 0 ≤ a ∧ a ≤ 1 ∧ p a < p (a+1) := by
    rcases w.base.either (x := 0) (by decide) with hr|hr
    · exact ⟨0,le_rfl,by decide,hr⟩
    exact ⟨1,by decide,le_rfl,hr⟩
  obtain ⟨b,hb,hb',he,h₂⟩ :
      ∃ b : ℤ, 0 ≤ b ∧ b ≤ 3 ∧ b%2=a%2 ∧ p b < p (b+2) := by
    rcases (w.base.band.patch a (by omega)).either (a := a)
      (by omega) (by decide : (0:ℤ)<2) (by omega) with hr|hr
    · exact ⟨a,ha,by omega,rfl,hr⟩
    exact ⟨a+2,by omega,by omega,by omega,by rwa [show a+2+2=a+2*2 by omega]⟩
  have cut {q r : ℤ} (hq : Tiny q) (hr : 0 ≤ r) (hr' : r < 8) (hf : p r < p (r+q)) :
      Restricted (early (stamp p) m i t) (i*m) q r := by
    intro u h₁ v h₂ ho ho' h₃ h₄
    obtain ⟨hu,ht⟩ := mem_early.mp h₁
    obtain ⟨hv,ht'⟩ := mem_early.mp h₂
    have := mem_row.mp hu
    have := mem_row.mp hv
    have := h _ hr hr'
    unfold stamp at ht ht'
    exact w.tooSoon hq hf ⟨hr,by omega,by omega⟩ ⟨hr,by omega,by omega⟩
      ho ho' (by omega) (by omega) (by omega) (by omega)
  exact portion hw hl (early_sub _ _ _ _) he (cut (by decide) ha (by omega) h₁)
    (cut (by decide) hb (by omega) h₂)

theorem Purse.rear {L : ℤ} (w : Purse p m) (hw : m=Q*l) (hl : 0 < l)
    (h : ∀ a : ℤ, L-8 ≤ a → a < L → (p a:ℤ) < t)
    (hs : 0 ≤ i*m) (hu : i*m+m ≤ L-8) (hv : L-i*m ≤ 16*start*m) :
    5*m ≤ 8*wt (early (stamp p) m i t) := by
  have hm := w.pos
  obtain ⟨a,ha,ha',h₁⟩ : ∃ a : ℤ, L-2 ≤ a ∧ a < L ∧ p (a-1) < p a := by
    rcases w.base.either (x := L-3) (by omega) with hr|hr
    · exact ⟨L-3+1,by omega,by omega,by rwa [add_sub_cancel_right]⟩
    exact ⟨L-3+1+1,by omega,by omega,by rwa [add_sub_cancel_right]⟩
  obtain ⟨b,hb,hb',he,h₂⟩ :
      ∃ b : ℤ, L-4 ≤ b ∧ b < L ∧ b%2=a%2 ∧ p (b-2) < p b := by
    have hh := (w.base.band.patch (a-4) (by omega)).either (a := a-4)
      (by omega) (by decide : (0:ℤ)<2) (by omega)
    rw [show a-4+2=a-2 by omega,show a-4+2*2=a by omega] at hh
    rcases hh with hr|hr
    · exact ⟨a-2,by omega,by omega,by omega,by rwa [show a-2-2=a-4 by omega]⟩
    exact ⟨a,by omega,ha',rfl,hr⟩
  let A := row m \ early (stamp p) m i t
  have cut {q r : ℤ} (hq : Tiny q) (hr : L-8 ≤ r) (hr' : r < L) (hf : p (r-q) < p r) :
      Restricted A (i*m) q r := by
    intro u h₁ v h₂ ho ho' h₃ h₄
    obtain ⟨hu',ht⟩ := mem_sdiff.mp h₁
    obtain ⟨hv',ht'⟩ := mem_sdiff.mp h₂
    have hh := (mem_new hu').mp ht
    have hh' := (mem_new hv').mp ht'
    have := mem_row.mp hu'
    have := mem_row.mp hv'
    have := h _ hr hr'
    unfold stamp at hh hh'
    exact w.tooLate hq hf ⟨by omega,by omega,by omega⟩ ⟨by omega,by omega,by omega⟩
      ho ho' (by omega) (by omega) (by omega) (by omega)
  have := portion hw hl sdiff_subset he (cut (by decide) (by omega) ha' h₁)
    (cut (by decide) (by omega) hb' h₂)
  rw [wt_diff (early_sub _ _ _ _),wt_row hm.le] at this
  omega

end Erdos195.Swell

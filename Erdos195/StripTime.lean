import Erdos195.StripPrice

/-! # Choosing a chronological cut between two large children -/

open Finset

namespace Erdos195.Strip

def early (p : Ranking) (t : ℕ) (S : Finset ℤ) := S.filter fun x => p x < t
def late (p : Ranking) (t : ℕ) (S : Finset ℤ) := S.filter fun x => t ≤ p x

variable {p : Ranking} {U V X Y W R : Finset ℤ} {q t : ℕ} {x : ℤ}

theorem mem_early : x ∈ early p t U ↔ x ∈ U ∧ p x < t := mem_filter
theorem mem_late : x ∈ late p t U ↔ x ∈ U ∧ t ≤ p x := mem_filter

theorem sizes (p : Ranking) (t : ℕ) (U : Finset ℤ) :
    #(early p t U)+#(late p t U) = #U := by
  simpa only [early,late,not_lt] using card_filter_add_card_filter_not
    (s := U) (fun x => p x < t)

theorem position (hp : Function.Injective p) (h : q ≤ #U) :
    ∃ t : ℕ, #(early p t U) = q := by
  have hex : ∃ t : ℕ, q ≤ #(early p t U) := by
    rcases U.eq_empty_or_nonempty with h0 | h0
    · exact ⟨0,by simp [h0] at *;omega⟩
    obtain ⟨x,_,hm⟩ := exists_max_image U p h0
    exact ⟨p x+1,h.trans (card_le_card fun y hy =>
      mem_early.mpr ⟨hy,Nat.lt_succ_of_le (hm _ hy)⟩)⟩
  have h0 := Nat.find_spec hex
  refine ⟨Nat.find hex,le_antisymm ?_ h0⟩
  cases ht : Nat.find hex with
  | zero => simp [early]
  | succ t =>
    have hl := Nat.find_min hex (m := t) (by omega)
    have h1 : #(early p (t+1) U \ early p t U) ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨ha,ha'⟩ := mem_sdiff.mp ha
      obtain ⟨hb,hb'⟩ := mem_sdiff.mp hb
      obtain ⟨h1,h2⟩ := mem_early.mp ha
      obtain ⟨h3,h4⟩ := mem_early.mp hb
      have := le_of_not_gt (fun h => ha' (mem_early.mpr ⟨h1,h⟩))
      have := le_of_not_gt (fun h => hb' (mem_early.mpr ⟨h3,h⟩))
      exact hp (by omega)
    have := card_le_card_sdiff_add_card (s := early p (t+1) U) (t := early p t U)
    omega

/-- At the earlier of the two q-th hits, one child has supplied
sources, and at least three q more visits to the other remain. -/
theorem cut (hp : Function.Injective p) (hu : 4*q ≤ #U) (hv : 4*q ≤ #V) :
    ∃ t : ℕ, (q ≤ #(early p t U) ∧ 3*q ≤ #(late p t V)) ∨
      (q ≤ #(early p t V) ∧ 3*q ≤ #(late p t U)) := by
  obtain ⟨s,hs⟩ := position hp (show q ≤ #U by omega)
  obtain ⟨t,ht⟩ := position hp (show q ≤ #V by omega)
  rcases le_total s t with h|h
  · have sub : late p t V ⊆ late p s V := fun x hx =>
      mem_late.mpr ⟨(mem_late.mp hx).1,h.trans (mem_late.mp hx).2⟩
    have := sizes p t V
    exact ⟨s,Or.inl ⟨hs.ge,le_trans (by omega) (card_le_card sub)⟩⟩
  · have sub : late p s U ⊆ late p t U := fun x hx =>
      mem_late.mpr ⟨(mem_late.mp hx).1,h.trans (mem_late.mp hx).2⟩
    have := sizes p s U
    exact ⟨t,Or.inr ⟨ht.ge,le_trans (by omega) (card_le_card sub)⟩⟩

theorem child (hw : W = X ∪ Y) (hp : Before p X Y)
    (hu : U ⊆ W) (hd : Disjoint U V)
    (hcl : ∀ a ∈ U, ∀ b ∈ U ∪ V, 2*b-a ∈ W → 2*b-a ∈ U)
    (hq : 0 < q) (h1 : q ≤ #(early p t (Y ∩ U))) (h2 : 3*q ≤ #(late p t (Y ∩ V)))
    (hr : #R ≤ q) :
    q^2 ≤ weight p W (Y \ R) := by
  let A := early p t U
  let L := late p t U
  let D := late p t (Y ∩ V)
  have he : early p t (Y ∩ U) ⊆ A := fun _ hx =>
    mem_early.mpr ⟨(mem_inter.mp (mem_early.mp hx).1).2,(mem_early.mp hx).2⟩
  obtain ⟨x,hx⟩ := card_pos.mp (hq.trans_le h1)
  obtain ⟨hx1,hx2⟩ := mem_early.mp hx
  have hly : L ⊆ Y := by
    intro b hb
    obtain ⟨hb1,hb2⟩ := mem_late.mp hb
    have hh := hu hb1
    rw [hw] at hh
    exact (mem_union.mp hh).resolve_left fun h => (hp b h x (mem_inter.mp hx1).1).not_ge
      (hx2.le.trans hb2)
  have hsub : L ∪ D ⊆ Y := union_subset hly
    (fun _ hz => (mem_inter.mp (mem_late.mp hz).1).1)
  have hsep : Disjoint L D := by
    apply disjoint_left.mpr
    intro b hl hD
    exact disjoint_left.mp hd (mem_late.mp hl).1 (mem_inter.mp (mem_late.mp hD).1).2
  have hL : #A+#L = #U := sizes _ _ _
  have hH := card_union_of_disjoint hsep
  change 3*q ≤ #D at h2
  refine robust (T := U) (A := A) (H := L ∪ D)
    ((filter_subset _ _).trans hu) ?_ hsub ?_ (h1.trans (card_le_card he))
    (by omega) (by omega) hr
  · intro a ha b hb
    have h : t ≤ p b := (mem_union.mp hb).elim
      (fun h => (mem_late.mp h).2) (fun h => (mem_late.mp h).2)
    exact (mem_early.mp ha).2.trans_le h
  · intro a ha b hb
    apply hcl a (mem_early.mp ha).1 b
    exact (mem_union.mp hb).elim (fun h => mem_union_left _ (mem_late.mp h).1)
      (fun h => mem_union_right _ (mem_inter.mp (mem_late.mp h).1).2)

end Erdos195.Strip

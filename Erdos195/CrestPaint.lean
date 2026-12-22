import Erdos195.CrestCost

/-! # Deleting steps without enough disjoint same-colour witnesses -/

namespace Erdos195.Crest
open Erdos195.Gale Erdos195.Squall Finset

/-- A witness keeps its exact stride and an arbitrary additional colour.
The supporting witnesses are disjoint among themselves. -/
def Hot (R : Finset Tile) (paint : Tile → ℕ) (m : ℕ) (a : Tile) :=
  ∃ V ⊆ R, m < V.card ∧ (V : Set Tile).PairwiseDisjoint sites ∧
    ∀ b ∈ V, b.2=a.2 ∧ paint b=paint a

open scoped Classical in
noncomputable def vetted (R : Finset Tile) (paint : Tile → ℕ) (m : ℕ) :=
  R.filter (Hot R paint m)

variable {R : Finset Tile} {D U s n m r : ℕ} {paint : Tile → ℕ} {a : Tile}

theorem mem_vetted : a ∈ vetted R paint m ↔ a ∈ R ∧ Hot R paint m a := by
  classical
  exact mem_filter

theorem Store.prune (h : Store R D U s)
    (hc : ∀ a ∈ R, paint a < r) (ht : n+U*r*m ≤ s) :
    Store (vetted R paint m) D U n := by
  classical
  refine ⟨?_,fun a ha => h.bound a (mem_vetted.mp ha).1⟩
  constructor
  intro d lo hi
  obtain ⟨V,hv,hh,hd,v⟩ := h.admits.at_mesh d lo hi
  let W := V.filter fun a => ¬Hot R paint m a
  let A := (Icc 1 U).image (d*·)
  let f := fun a : Tile => (a.2,paint a)
  have size : W.card ≤ m*#(A ×ˢ range r) := by
    have map (a) (ha : a ∈ W) : f a ∈ A ×ˢ range r := by
      have ha' := (mem_filter.mp ha).1
      refine mem_product.mpr ⟨?_,mem_range.mpr (hc a (hv ha'))⟩
      obtain ⟨q,hq⟩ := v a ha'
      obtain ⟨hl,hu⟩ := h.bound a (hv ha')
      have hq' : q ≤ U := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < d by omega)
        rw [←hq]
        exact hu.trans (by rw [mul_comm];gcongr)
      refine mem_image.mpr ⟨q,mem_Icc.mpr ⟨?_,hq'⟩,hq.symm⟩
      exact Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hq;omega)
    apply card_le_mul_card_image_of_maps_to (f := f) map
    intro t _
    by_contra! h'
    let P := W.filter fun b => f b=t
    obtain ⟨a,ha⟩ := card_pos.mp (lt_of_le_of_lt (by omega : 0 ≤ m) h')
    obtain ⟨ha',he⟩ := mem_filter.mp ha
    have sub : P ⊆ V := fun b hb => (mem_filter.mp (mem_filter.mp hb).1).1
    apply (mem_filter.mp ha').2
    refine ⟨P,sub.trans hv,h',fun _ hb _ hc' => hd (sub hb) (sub hc'),?_⟩
    intro b hb
    exact Prod.mk.inj ((mem_filter.mp hb).2.trans he.symm)
  have bound : W.card ≤ U*r*m := by
    refine size.trans ?_
    rw [card_product,card_range,mul_comm m]
    have hu : A.card ≤ U := by
      refine card_image_le.trans ?_
      rw [Nat.card_Icc];omega
    gcongr
  refine ⟨V.filter (Hot R paint m),?_,?_,?_,fun a ha => v a (mem_filter.mp ha).1⟩
  · intro a ha
    exact mem_vetted.mpr ⟨hv (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  · have := show #(V.filter (Hot R paint m))+W.card=V.card from card_filter_add_card_filter_not ..
    omega
  · exact fun _ ha _ hb => hd (mem_filter.mp ha).1 (mem_filter.mp hb).1

end Erdos195.Crest

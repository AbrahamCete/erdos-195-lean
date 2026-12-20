import Erdos195.StackCount

/-! # Recovering multiplicity by two ordered arms of a grid

From large row and column samples without any forbidden complete rectangle,
find a corner with many usable rows below it and columns to its left.
Their reflected outputs form two disjoint sets apart from the corner.
-/

namespace Erdos195.Stack

open Finset
open scoped Classical

def Supply (m : ℕ) (Q : ℤ → Prop) := ∃ A : Finset ℤ, A.card = m ∧ ∀ x ∈ A, Q x

variable {K s m n : ℕ} {F : ℤ → ℤ → Prop} {A B : Finset ℤ} {Q P : ℤ → Prop}

theorem supply (h : m ≤ A.card) (e : ∀ a ∈ A, Q a) : Supply m Q := by
  obtain ⟨B,hb,he⟩ := exists_subset_card_eq h
  exact ⟨B,he,fun a ha => e _ (hb ha)⟩

theorem Supply.mono (h : Supply m Q) (e : ∀ a, Q a → P a) : Supply m P := by
  obtain ⟨A,ha,f⟩ := h
  exact ⟨A,ha,fun a h₀ => e _ (f _ h₀)⟩

theorem Supply.map (h : Supply m Q) (u : ℤ → ℤ)
    (hu : ∀ a, Q a → P (u a))
    (inj : ∀ a b, Q a → Q b → u a = u b → a = b) : Supply m P := by
  obtain ⟨A,ha,f⟩ := h
  refine ⟨A.image u,(card_image_iff.mpr (fun {x} hx {y} hy =>
    inj x y (f x hx) (f y hy))).trans ha,?_⟩
  intro a he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  exact hu _ (f x hx)

theorem Supply.pick (h : Supply m Q) (e : n < m) (t : A.card ≤ n) :
    ∃ a, Q a ∧ a ∉ A := by
  obtain ⟨B,hb,f⟩ := h
  obtain ⟨a,ha,hn⟩ := exists_mem_notMem_of_card_lt_card (show A.card < B.card by omega)
  exact ⟨a,f a ha,hn⟩

theorem Supply.one (h : Supply m Q) (hm : 1 ≤ m) : ∃ a, Q a := by
  obtain ⟨a,ha,_⟩ := h.pick (A := ∅) (by omega : 0 < m) (by simp)
  exact ⟨a,ha⟩

theorem Supply.half (h : Supply (2*m) Q) (P : ℤ → Prop) :
    Supply m (fun a => Q a ∧ P a) ∨ Supply m (fun a => Q a ∧ ¬P a) := by
  obtain ⟨A,he,f⟩ := h
  have hc := card_filter_add_card_filter_not (s := A) P
  by_cases ha : m ≤ (A.filter P).card
  · exact .inl (supply ha (fun _ hx => ⟨f _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩))
  · exact .inr (supply (show m ≤ (A.filter (fun a => ¬P a)).card by omega)
      (fun _ hx => ⟨f _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩))

theorem remaining {b : ℤ} (h : loss F A b ≤ m) :
    A.card ≤ (A.filter (fun a => ¬F a b)).card + m := by
  have he := card_filter_add_card_filter_not (s := A) (fun a => F a b)
  unfold loss at h
  omega

private theorem corner (h : Thin K F) (c : Size K s m) (ha : A.card = 8*m)
    (hb : B.card = 14*m) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ L D : Finset ℤ, 5*m ≤ L.card ∧ 12*m ≤ D.card ∧
      (∀ x ∈ L, x ∈ A ∧ x < a ∧ ¬F x b) ∧ (∀ y ∈ D, y ∈ B ∧ y ≤ b ∧ ¬F a y) := by
  obtain ⟨E,he,hg⟩ := few (transpose h) c (A := B) (by omega)
  obtain ⟨W,hw,hi⟩ := few h c (A := A) (by omega)
  have := c.room
  have := c.pos
  have hc := le_card_sdiff E A
  have hs : (A \ E).Nonempty := card_pos.mp (by omega)
  let a := (A \ E).max' hs
  have hm := mem_sdiff.mp (max'_mem (A \ E) hs)
  let Z := B.filter (fun y => ¬F a y)
  have hz : B.card ≤ Z.card+m := remaining (hg a hm.2)
  let D := Z \ W
  have hd : 12*m ≤ D.card := by have := le_card_sdiff W Z; unfold D; omega
  have hd' : D.Nonempty := card_pos.mp (by omega)
  let b := D.max' hd'
  have hn := mem_sdiff.mp (max'_mem D hd')
  let L := ((A \ E).erase a).filter (fun x => ¬F x b)
  have cost : loss F ((A \ E).erase a) b ≤ m := by
    apply le_trans _ (hi b hn.2)
    exact card_le_card (filter_subset_filter _ ((erase_subset _ _).trans sdiff_subset))
  have hl : 5*m ≤ L.card := by
    have hr : ((A \ E).erase a).card ≤ L.card + m := remaining cost
    have hy : ((A \ E).erase a).card+1 = (A \ E).card := card_erase_add_one (max'_mem (A \ E) hs)
    omega
  refine ⟨a,hm.1,b,(mem_filter.mp hn.1).1,L,D,hl,hd,?_,?_⟩
  · intro x hx
    obtain ⟨hx',hg'⟩ := mem_filter.mp hx
    obtain ⟨hne,he'⟩ := mem_erase.mp hx'
    exact ⟨(mem_sdiff.mp he').1,lt_of_le_of_ne (le_max' _ _ he') hne,hg'⟩
  · intro y hy
    obtain ⟨hy',hg'⟩ := mem_filter.mp (mem_sdiff.mp hy).1
    exact ⟨hy',le_max' D y hy,hg'⟩

theorem cross (h : Thin K F) (c : Size K s m) (ha : A.card = 8*m)
    (hb : B.card = 14*m)
    (e : ∀ a ∈ A, ∀ b ∈ B, ¬F a b → Q (2*b-a)) : Supply (16*m) Q := by
  obtain ⟨a,h₀,b,h₁,L,D,hl,hd,f,g⟩ := corner h c ha hb
  let I := L.image (fun x => 2*b-x)
  let J := D.image (fun y => 2*y-a)
  have hi : I.card = L.card := card_image_of_injective _ (fun x y he => by omega)
  have hj : J.card = D.card := card_image_of_injective _ (fun x y he => by omega)
  have dis : Disjoint I J := by
    apply disjoint_left.mpr
    intro t ht hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨y,hy,he⟩ := mem_image.mp hu
    have := (f x hx).2.1
    have := (g y hy).2.1
    omega
  apply supply (A := I ∪ J) (by rw [card_union_of_disjoint dis,hi,hj]; omega)
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact e _ (f t ht).1 b h₁ (f t ht).2.2
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact e a h₀ _ (g t ht).1 (g t ht).2.2

end Erdos195.Stack

import Erdos195.FiniteColours
import Mathlib.Combinatorics.Pigeonhole

/-!
# Disjoint parallel copies in a finite colour interval

Use one progression per block, then put both its colour and its step
in the pigeonhole label. The common step is bounded independently of
the number of copies.
-/

namespace Erdos195.Pivot

open Finset

def Parallel (k d : ℕ) (X : Finset ℕ) :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ i j : ℕ, i < k → j < k → x+d*i = y+d*j → x = y ∧ i = j

theorem parallel (k : ℕ) (hk : 0 < k) (κ : Type) [Finite κ] [Nonempty κ] :
    ∃ L H : ℕ, 0 < L ∧ 0 < H ∧ ∀ (m : ℕ) (C : ℕ → κ),
    ∃ (d : ℕ) (c : κ) (X : Finset ℕ), 0 < d ∧ d ≤ L ∧ m ≤ #X ∧ Parallel k d X ∧
      ∀ x ∈ X, ∀ j < k, x+d*j < H*m ∧ C (x+d*j) = c := by
  classical
  let := Fintype.ofFinite κ
  obtain ⟨L,hL⟩ := Barrage.colour_interval k κ
  obtain ⟨c₀⟩ := (inferInstance : Nonempty κ)
  obtain ⟨_,_,_,hp,hq,_⟩ := hL (fun _ => c₀)
  have hl : 0 < L := hp.trans_le hq
  let E := κ × Fin (L+1)
  let N := Fintype.card E
  have hn : 0 < N := Fintype.card_pos
  refine ⟨L,L*N,hl,Nat.mul_pos hl hn,?_⟩
  intro m C
  have hall (b : ℕ) := hL (fun y => C (L*b+y))
  choose a d c hpos hle h using hall
  let lab : ℕ → E := fun b => (c b,⟨d b,Nat.lt_succ_of_le (hle b)⟩)
  let start := fun b => L*b+a b
  have bounds (b i : ℕ) (hi : i < k) :
      L*b ≤ start b+d b*i ∧ start b+d b*i < L*(b+1) := by
    have := (h b i hi).1
    unfold start
    rw [Nat.mul_succ]
    omega
  have unique (b t i j : ℕ) (hi : i < k) (hj : j < k)
      (he : start b+d b*i = start t+d t*j) : b = t := by
    have hb := bounds b i hi
    have ht := bounds t j hj
    rcases lt_trichotomy b t with h₁ | h₁ | h₁
    · have := Nat.mul_le_mul_left L (show b+1 ≤ t from h₁)
      omega
    · exact h₁
    · have := Nat.mul_le_mul_left L (show t+1 ≤ b from h₁)
      omega
  have hinj : Function.Injective start := by
    intro b t he
    exact unique b t 0 0 hk hk (by simpa only [mul_zero,add_zero] using he)
  obtain ⟨v,_,hv⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := Finset.range (N*m)) (t := (univ : Finset E)) (f := lab) (n := m)
    (fun _ _ => mem_univ _) univ_nonempty (by rw [card_range,card_univ])
  let S := (Finset.range (N*m)).filter (fun b => lab b = v)
  have hs (b) (hb : b ∈ S) : b < N*m ∧ c b = v.1 ∧ d b = v.2.val := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hb
    exact ⟨mem_range.mp h₁,congrArg Prod.fst h₂,congrArg (fun z : E => z.2.val) h₂⟩
  by_cases hm : m = 0
  · exact ⟨1,c₀,∅,by decide,hl,by simp [hm],by simp [Parallel],by simp⟩
  obtain ⟨b₀,hb₀⟩ := Finset.card_pos.mp (show 0 < #S from (Nat.pos_of_ne_zero hm).trans_le hv)
  have he := (hs b₀ hb₀).2.2
  have hd : 0 < v.2.val := he ▸ hpos b₀
  refine ⟨v.2.val,v.1,S.image start,hd,he ▸ hle b₀,
    by rw [card_image_of_injective _ hinj]; exact hv,?_,?_⟩
  · intro x hx y hy i j hi hj heq
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    have he' : b = t := unique b t i j hi hj
      (by rw [(hs b hb).2.2,(hs t ht).2.2]; exact heq)
    subst t
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel heq)⟩
  · intro x hx j hj
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨hbl,hc,hv'⟩ := hs b hb
    rw [← hv',Nat.mul_assoc]
    refine ⟨(bounds b j hj).2.trans_le (Nat.mul_le_mul_left L hbl),?_⟩
    unfold start
    rw [Nat.add_assoc]
    exact (h b j hj).2.trans hc

end Erdos195.Pivot

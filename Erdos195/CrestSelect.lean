import Erdos195.CrestStore

/-! # Choosing a crossing on every prescribed surviving mesh -/

namespace Erdos195.Crest
open Erdos195.Gale Erdos195.Squall Finset

open Erdos195.Strait

variable {R : Finset Tile} {D U s n : ℕ} {E W L : Finset ℕ}

/-- The mesh labels of the matching may be prescribed, not just its size. -/
theorem Store.select (h : Store R D U s)
    (hl : L ⊆ live D U W) (he : E.card+3*(L.card-1) ≤ s) :
    ∃ S : Finset Tile, S.card=L.card ∧ Pack S E (fun a => a ∈ R ∧ a.2 ∉ W) ∧
      Set.InjOn Prod.snd (S : Set Tile) ∧
      (∀ a ∈ S, ∃ d ∈ L, d ∣ a.2) ∧ ∀ d ∈ L, ∃ a ∈ S, d ∣ a.2 := by
  induction L using Finset.induction_on with
  | empty => exact ⟨∅,rfl,⟨by simp,by simp,by simp⟩,by simp,by simp,by simp⟩
  | @insert d L nd ih =>
    rw [card_insert_of_notMem nd] at he ⊢
    rw [Nat.add_sub_cancel] at he
    obtain ⟨hd,hL⟩ := insert_subset_iff.mp hl
    obtain ⟨S,hs,c,q,u,v⟩ := ih hL (by omega)
    have ht : (E ∪ S.biUnion sites).card ≤ s := (card_union_le ..).trans (by
      have := Squall.toll S;omega)
    obtain ⟨lo,hi⟩ := band (mem_sdiff.mp hd).1
    obtain ⟨V,hv,hc,_,hb⟩ := (h.admits.clean ht).at_mesh d lo hi
    obtain ⟨a,ha⟩ := card_pos.mp hc
    obtain ⟨hr,hh⟩ := mem_filter.mp (hv ha)
    have dv := hb a ha
    obtain ⟨na,ca⟩ := c.add ⟨hr,h.safe hd hr dv⟩ hh
    refine ⟨insert a S,by rw [card_insert_of_notMem na,hs],ca,?_,?_,?_⟩
    · rw [coe_insert]
      refine (Set.injOn_insert na).mpr ⟨q,?_⟩
      rintro ⟨b,hb',e⟩
      obtain ⟨i,hi',iv⟩ := u b hb'
      obtain ⟨h₁,h₂⟩ := h.bound a hr
      have eq := unique (mem_sdiff.mp (hL hi')).1 (mem_sdiff.mp hd).1 h₁ h₂ (e ▸ iv) dv
      exact nd (eq ▸ hi')
    · intro b h'
      rcases mem_insert.mp h' with rfl | hb'
      · exact ⟨d,mem_insert_self ..,dv⟩
      obtain ⟨i,hi',iv⟩ := u b hb'
      exact ⟨i,mem_insert_of_mem hi',iv⟩
    · intro i h'
      rcases mem_insert.mp h' with rfl | hi'
      · exact ⟨a,mem_insert_self ..,dv⟩
      obtain ⟨b,hb',iv⟩ := v i hi'
      exact ⟨b,mem_insert_of_mem hb',iv⟩

theorem Store.rainbow (h : Store R D U s)
    (he : E.card+3*n ≤ s) (hw : W.card+n < #(rough D U)) :
    ∃ S : Finset Tile, S.card=n+1 ∧ Pack S E (fun a => a ∈ R ∧ a.2 ∉ W) ∧
      Set.InjOn Prod.snd (S : Set Tile) := by
  have nh : n+1 ≤ #(live D U W) := by have := losses D U W;omega
  obtain ⟨L,hl,hc⟩ := exists_subset_card_eq nh
  obtain ⟨S,hs,c,f,_⟩ := h.select hl (E := E) (by omega)
  exact ⟨S,hs.trans hc,c,f⟩

end Erdos195.Crest

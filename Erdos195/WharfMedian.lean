import Erdos195.WharfPrivate

/-! # A spatial median for a common chronological cut -/

namespace Erdos195.Wharf
open Finset Erdos195.RayMerge

variable {D : Finset ℤ} {m : ℕ}

theorem split_at (h : m < #D) : ∃ z ∈ D, #{x ∈ D | x < z} = m := by
  induction m generalizing D with
  | zero =>
    obtain ⟨z,f,t⟩ := D.exists_min_image id (card_pos.mp h)
    exact ⟨z,f,card_eq_zero.mpr (eq_empty_of_forall_notMem (fun x a =>
      not_lt_of_ge (t x (mem_filter.mp a).1) (mem_filter.mp a).2))⟩
  | succ m ih =>
    obtain ⟨x,f,t⟩ := D.exists_min_image id (card_pos.mp (by omega))
    have := card_erase_of_mem f
    obtain ⟨z,a,g⟩ := ih (D:=D.erase x) (by omega)
    obtain ⟨v,u⟩ := mem_erase.mp a
    have l : x < z := lt_of_le_of_ne (t z u) v.symm
    rw [filter_erase] at g
    have e := card_erase_of_mem (show x ∈ D.filter (· < z) from mem_filter.mpr ⟨f,l⟩)
    have i := card_pos.mpr (show (D.filter (· < z)).Nonempty from ⟨x,mem_filter.mpr ⟨f,l⟩⟩)
    exact ⟨z,u,by omega⟩

def above (D : Finset ℤ) (z : ℤ) := (D.filter (z ≤ ·)).image (fun x => (x-z).toNat)
def below (D : Finset ℤ) (z : ℤ) := (D.filter (· < z)).image (fun x => (z-1-x).toNat)

theorem above_mem {z : ℤ} {x : ℕ} : x ∈ above D z ↔ z+x ∈ D := by
  constructor
  · intro h
    obtain ⟨a,u,e⟩ := mem_image.mp h
    obtain ⟨k,v⟩ := mem_filter.mp u
    rwa [show z+(x:ℤ) = a by omega]
  exact fun h => mem_image.mpr ⟨z+x,mem_filter.mpr ⟨h,by omega⟩,by omega⟩

theorem below_mem {z : ℤ} {x : ℕ} : x ∈ below D z ↔ z+(-1-x) ∈ D := by
  constructor
  · intro h
    obtain ⟨a,u,e⟩ := mem_image.mp h
    obtain ⟨k,v⟩ := mem_filter.mp u
    rwa [show z+(-1-(x:ℤ)) = a by omega]
  exact fun h => mem_image.mpr ⟨z+(-1-x),mem_filter.mpr ⟨h,by omega⟩,by omega⟩

theorem median (h : m < #D) :
    ∃ z ∈ D, #(below D z) = m ∧ #(above D z)+m = #D := by
  obtain ⟨z,t,g⟩ := split_at h
  have v := card_filter_add_card_filter_not (s:=D) (· < z)
  simp only [not_lt] at v
  refine ⟨z,t,?_,?_⟩
  · unfold below
    rw [card_image_of_injOn,g]
    intro x h y k e
    have := (mem_filter.mp h).2
    have := (mem_filter.mp k).2
    dsimp only at e
    omega
  unfold above
  rw [card_image_of_injOn]
  · omega
  intro x h y k e
  have := (mem_filter.mp h).2
  have := (mem_filter.mp k).2
  dsimp only at e
  omega

end Erdos195.Wharf

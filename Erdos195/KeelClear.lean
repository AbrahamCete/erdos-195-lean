import Erdos195.KeelPrune

/-! # Clearing the two opposite endpoints and both outer points together -/

namespace Erdos195.Keel

open Finset

variable {N K D h a d z x y : ℕ} {E F W : Finset ℕ}

theorem clearSites.lt (hn : 0 < N) (hd : d ∈ band N D) (hz : z ∈ clearSites E F D d) :
    z < d := lt_of_lt_of_le (mem_range.mp (mem_sdiff.mp hz).1)
  ((Nat.le_mul_of_pos_left _ hn).trans (mem_Ico.mp hd).1)

theorem Frame.step (f : Frame K N a h) : h ∈ Icc 1 N := by
  obtain ⟨_,l,u⟩ := f
  rw [add_mul,one_mul] at l
  exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem Frame.clear (f : Frame K N a h) (hd : d ∈ clearSteps W N D)
    (hz : z ∈ clearSites E F D d) : Clear E F W (first a d z) (other a h d z) := by
  obtain ⟨u,v⟩ := mem_filter.mp hd
  have hn := (mem_Icc.mp f.step).1.trans (mem_Icc.mp f.step).2
  have lo := clearSites.lt hn u hz
  have l := f.lane lo
  have h₁ := l.residue
  have h₂ := l.opposite (by omega)
  have no := (mem_sdiff.mp hz).2
  have good (x) (hx : x%d = z) : x ∉ E :=
    fun he => no (mem_union_left _ (mem_image.mpr ⟨x,he,hx⟩))
  unfold Clear
  dsimp only
  rw [(f.bounds lo).2.2.1]
  refine ⟨good _ h₁,good _ ?_,good _ ?_,?_,v h f.step⟩
  · rw [Nat.add_mul_mod_self_right,h₁]
  · rw [←mul_assoc,Nat.add_mul_mod_self_right,h₁]
  intro hv
  exact no (mem_union_right _ (mem_image.mpr ⟨_,hv,by omega⟩))

theorem Lane.residues (l : Lane K N d z x y) :
    (x+(x+y+1))%d = z ∧ (x+2*(x+y+1))%d = z := by
  obtain ⟨m,e⟩ := l.step
  rw [e,mul_comm d,←mul_assoc,Nat.add_mul_mod_self_right,
    Nat.add_mul_mod_self_right,l.residue]
  exact ⟨rfl,rfl⟩

end Erdos195.Keel

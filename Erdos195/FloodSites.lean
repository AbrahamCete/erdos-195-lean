import Erdos195.FloodFront

/-! # Physical witnesses and the cost of coarse layers -/

namespace Erdos195.Flood
open Tide Finset

variable {w : Board} {d x s r : ℤ} {j : ℕ}

theorem Offence.up (h : Offence (w.down s) x d) :
    Offence w (2*x+s) (2*d) := by
  simp only [Offence,Board.down,Asc,DownFour,child] at h ⊢
  rw [show 2*(x+d)+s = 2*x+s+2*d by ring,
    show 2*(x+2*d)+s = 2*x+s+2*(2*d) by ring,
    show 2*(x+3*d)+s = 2*x+s+3*(2*d) by ring] at h
  omega

def Witness (w : Board) (j : ℕ) (r : ℤ) := 0 ≤ r ∧ r < 2^j ∧
  ∃ x t : ℤ, 0 < t ∧ t%128 ≠ 0 ∧ (2:ℤ)^j ∣ x-r ∧ Offence w x (2^j*t)

theorem Witness.up (h : Witness (w.down s) j r) (hs : 0 ≤ s ∧ s < 2) :
    Witness w (j+1) (2*r+s) := by
  obtain ⟨hl,hu,x,t,h₀,h₁,h₂,h₃⟩ := h
  unfold Witness
  rw [pow_succ']
  refine ⟨by omega,by omega,2*x+s,t,h₀,h₁,?_,?_⟩
  · rw [show 2*x+s-(2*r+s)=2*(x-r) by ring]
    exact mul_dvd_mul_left _ h₂
  · rw [mul_assoc]; exact h₃.up

theorem witness (h : r ∈ spots w j) : Witness w j r := by
  induction j generalizing w r with
  | zero =>
    rw [spots] at h
    split at h
    · rename_i ht
      obtain ⟨x,d,hd,he,hx⟩ := ht
      obtain rfl := mem_singleton.mp h
      simpa only [Witness,pow_zero,one_mul] using
        (show (0:ℤ) ≤ 0 ∧ (0:ℤ) < 1 ∧ ∃ x t : ℤ, 0 < t ∧ t%128 ≠ 0 ∧
          (1:ℤ) ∣ x-0 ∧ Offence w x t from
            ⟨le_rfl,by decide,x,d,hd,he,one_dvd _,hx⟩)
    · exact False.elim (notMem_empty _ h)
  | succ j ih =>
    rw [spots] at h
    rcases mem_union.mp h with h|h
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      simpa only [add_zero] using (ih hv).up ⟨le_rfl,by decide⟩
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact (ih hv).up ⟨by decide,by decide⟩

theorem cap (w : Board) (j : ℕ) : (spots w j).card ≤ 2^j := by
  have hh : spots w j ⊆ Ico 0 (2^j : ℤ) := fun _ h =>
    mem_Ico.mpr ⟨(witness h).1,(witness h).2.1⟩
  have := card_le_card hh
  rw [Int.card_Ico] at this
  have hc : ((spots w j).card:ℤ) ≤ 2^j := by simpa using this
  exact_mod_cast hc

theorem coarse (w : Board) (j : ℕ) : pressure w j < 2^j := by
  unfold pressure
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,pow_succ']
    have := cap w j
    omega

end Erdos195.Flood

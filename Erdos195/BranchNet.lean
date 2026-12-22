import Erdos195.FlareRays

/-! # Arbitrary lifts of all dyadic residue classes -/

namespace Erdos195.Branch

abbrev Pile := ℤ → Prop

def Hit (P : Pile) (k : ℕ) (r : ℤ) := ∃ z : ℤ, P (r+2^k*z)
def Cover (P : Pile) (k : ℕ) := ∀ r : ℤ, Hit P k r
def slice (P : Pile) (k : ℕ) (r : ℤ) : Pile := fun z => P (r+2^k*z)

variable {P Q : Pile} {k i : ℕ}

theorem Cover.weaken (h : Cover P k) (hi : i ≤ k) : Cover P i := by
  intro r
  obtain ⟨z,hz⟩ := h r
  refine ⟨2^(k-i)*z,?_⟩
  rwa [←mul_assoc, ←pow_add,Nat.add_sub_of_le hi]

theorem Cover.mono (h : Cover P k) (hs : ∀ x, P x → Q x) : Cover Q k :=
  fun r => let ⟨z,hz⟩ := h r; ⟨z,hs _ hz⟩

theorem Cover.slice (h : Cover P (i+k)) (r : ℤ) : Cover (Branch.slice P i r) k := by
  intro t
  obtain ⟨z,hz⟩ := h (r+2^i*t)
  exact ⟨z,by unfold Branch.slice;rw [mul_add, ←mul_assoc,←pow_add,←add_assoc]; exact hz⟩

theorem Cover.shift (h : Cover P k) (z : ℤ) : Cover (fun x => P (z-x)) k := by
  intro t
  obtain ⟨w,hw⟩ := h (z-t)
  exact ⟨-w,by change P _; rwa [show z-(t+2^k*(-w)) = z-t+2^k*w by ring]⟩

end Erdos195.Branch

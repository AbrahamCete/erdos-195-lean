import Erdos195.KeelGate

/-! # Wide threats in every residue, with their exact opposite-ray endpoints -/

namespace Erdos195.Keel

open Erdos195.RayMerge Finset

/-- All four signed sites lie over residue z mod d. The first is -1-y. -/
structure Lane (K N d z x y : ℕ) : Prop where
  start : d ≤ x
  wide : K*(x+1) ≤ y
  stop : x+2*(x+y+1) < (N+1)*d
  step : d ∣ x+y+1
  residue : x%d = z

variable {A B : Ray} {K N x y a h z d : ℕ} {s : Bool}

theorem Frame.lane (f : Frame K N a h) (hz : z < d) :
    Lane K N d z (first a d z) (other a h d z) := by
  obtain ⟨hl,hu,e,hh⟩ := f.bounds hz
  refine ⟨hl,hu,by rwa [e],by rw [e];exact dvd_mul_left _ _,?_⟩
  simp only [first,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hz]

theorem Lane.opposite (l : Lane K N d z x y) (hd : 0 < d) :
    y%d+z+1=d := by
  have t := Nat.mod_eq_zero_of_dvd l.step
  have s : (x%d+y%d+1)%d=0 := by
    rw [←Nat.mod_add_mod (x%d+y%d),←Nat.add_mod,Nat.mod_add_mod]
    exact t
  have h := Nat.mod_lt x hd
  have g := Nat.mod_lt y hd
  rw [←l.residue,add_comm (y%d)]
  apply le_antisymm
  · by_contra! e
    rw [Nat.mod_eq_sub_mod e.le,Nat.mod_eq_of_lt (by omega)] at s
    omega
  exact Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero s)

theorem covers.every (f : covers K N) (ha : Function.Injective A) (ca : RayMerge.Clean A)
    (s : Bool) (hz : z < d) : ∃ x y, Lane K N d z x y ∧ Gate A s x y := by
  obtain ⟨a,h,v,g⟩ := f.ray ha ca s z (show 0 < d by omega)
  exact ⟨_,_,v.lane hz,v.gate hz g⟩

/-- If every possible direct arrow out of the near endpoint is blocked,
the same residue contains a radial inversion of large ratio. -/
theorem covers.block (f : covers K N) (ha : Function.Injective A) (ca : RayMerge.Clean A)
    (v : NoCross A B) (hz : z < d)
    (h : ∀ x y, Lane K N d z x y → Across A B (!s) x y) :
    ∃ x y, Lane K N d z x y ∧ Gate A s x y ∧ Sign (!s) (A x) (A (x+(x+y+1))) := by
  obtain ⟨x,y,l,g⟩ := f.every ha ca s hz
  exact ⟨x,y,l,g,g.block ha v (h x y l)⟩

/-- Consequently at least d residues supply either a far inversion or
a direct demand on a specified opposite ray. No density of visits is assumed. -/
theorem covers.price (f : covers K N) (ha : Function.Injective A) (ca : RayMerge.Clean A)
    (B : Ray) (s : Bool) (hz : z < d) :
    ∃ x y, Lane K N d z x y ∧ Gate A s x y ∧
      (Sign (!s) (A x) (A (x+(x+y+1))) ∨ Arrow A B s x y) := by
  obtain ⟨x,y,l,g⟩ := f.every ha ca s hz
  refine ⟨x,y,l,g,?_⟩
  by_cases e : Sign s (A x) (A (x+(x+y+1)))
  · exact Or.inr (g.arrow e)
  have := ha.ne (show x ≠ x+(x+y+1) by omega)
  left
  cases s <;> simp only [Sign,Bool.not_false,Bool.not_true,Bool.false_eq_true,
    ↓reduceIte] at e ⊢ <;> omega

end Erdos195.Keel

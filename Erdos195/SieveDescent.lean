import Erdos195.SieveWords

/-!
# An outward chain of cheaper active words when the charge converges

Every scale uses two comparisons, from the fourth block to the sixth
and then to the fourth block at the next scale. Even the much weaker
one-sided closure, with no additive offset, must include the chain.
-/

namespace Erdos195.Sieve

open Ray
open scoped Classical

variable {D : Set ℕ} {e : Preference} {t j : ℕ} {x y : ℤ}

theorem extend_word (hj : j < 2^(mask D t).card) (e : Preference) :
    ∃ z : ℤ, 4*2^(t+1) ≤ z ∧ z < 5*2^(t+1) ∧
      Fixed D e (t+1) z ∧ label D e z t = j := by
  let d := if t ∈ D then 2*j else j
  have hd : d < 2^(mask D (t+1)).card := by
    rw [mask_step]
    unfold d
    split <;> first | exact hj | (rw [pow_succ]; omega)
  obtain ⟨z,hz,hz',hf,hl⟩ := lift_word D e (t+1) d hd 4
  refine ⟨z,hz,hz',hf,?_⟩
  rw [label] at hl
  unfold d at hl
  split_ifs at hl <;> omega

theorem upper_floor (D : Set ℕ) (e : Preference) (t : ℕ) (x : ℤ) :
    upper D e x t ≤ upper D e x (t+1) + fee D t := by
  unfold upper fee
  rw [add_div]
  apply add_le_add_left
  rw [label,mask_step]
  split
  · rw [pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
    split <;> push_cast <;> nlinarith [show 0 < (2:ℝ)^(mask D t).card by positivity]
  · exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Only larger, at most doubled, predecessors need be requested. -/
def Outward (D : Set ℕ) (e : Preference) (F : Set ℤ) :=
  ∀ x ∈ F, ∀ y, x < y → y ≤ 2*x → ∀ k ∈ D, Split k y x → code e y < code e x → y ∈ F

structure Block (D : Set ℕ) (e : Preference) (F : Set ℤ) (t : ℕ) (x : ℤ) : Prop where
  mem : x ∈ F
  lo : 4*2^t ≤ x
  hi : x < 5*2^t
  fixed : Fixed D e t x

variable {F : Set ℤ}

theorem Block.advance (b : Block D e F t x) (h : Outward D e F)
    (hu : 3*fee D t < upper D e x t) :
    ∃ z, Block D e F (t+1) z ∧ upper D e x t ≤ upper D e z (t+1) + 3*fee D t := by
  let r := label D e x t
  have hr : r < 2^(mask D t).card := label_lt _ _ _ _
  have h₂ : 2 ≤ r := by
    unfold fee upper at hu
    rw [← mul_div_assoc,mul_one,div_lt_div_iff_of_pos_right (by positivity)] at hu
    unfold r
    exact_mod_cast (show (2:ℝ) ≤ label D e x t by linarith)
  obtain ⟨y,hy,hy',fy,ly⟩ := lift_word D e t (r-1) (by omega) 6
  obtain ⟨z,hz,hz',fz,lz⟩ := extend_word (D := D) (t := t) (j := r-2) (by omega) e
  have hx : label D e x t = r := rfl
  obtain ⟨k,hk,sk,ok⟩ := fy.compare b.fixed (by omega)
  have hlo := b.lo
  have hhi := b.hi
  have hpos : (0:ℤ) < 2^t := by positivity
  have my := h x b.mem y (by omega) (by omega) k hk sk ok
  obtain ⟨k',hk',sk',ok'⟩ := (fz.short (Nat.le_succ t)).compare fy (by omega)
  have mz : z ∈ F := by
    rw [pow_succ] at hz hz'
    exact h y my z (by omega) (by omega) k' hk' sk' ok'
  refine ⟨z,⟨mz,hz,hz',fz⟩,?_⟩
  have he : upper D e x t = upper D e z t + 2*fee D t := by
    unfold upper fee
    rw [lz,hx,← mul_div_assoc,← add_div,Nat.cast_sub h₂]
    push_cast
    ring
  linarith [upper_floor D e t z]

end Erdos195.Sieve

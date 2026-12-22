import Erdos195.BranchLog

/-! # A common direction on a grid, including all its subprogressions -/

namespace Erdos195.Branch
open Surge

variable {p : Ranking}

theorem grove (hp : Function.Injective p) (h4 : FourFree p) (r e : ℤ) (he : 0 < e) :
    ∃ b q s : ℤ, e ∣ b-r ∧ e ∣ q ∧ 0 < q ∧ (s=1 ∨ s= -1) ∧
      ∀ a : ℤ, q ∣ a-b → AllAt p s a := by
  by_cases h : ∀ a : ℤ, e ∣ a-r → AllAt p 1 a
  · exact ⟨r,e,1,by simp,dvd_refl _,he,.inl rfl,h⟩
  push Not at h
  obtain ⟨b,hb,h⟩ := h
  unfold AllAt at h
  push Not at h
  obtain ⟨d,hd,h⟩ := h
  refine ⟨b,d*e,-1,hb,dvd_mul_left _ _,mul_pos hd he,.inr rfl,fun a ha => ?_⟩
  obtain ⟨s,hs,hg⟩ := ray hp h4 a
  rcases hs with rfl|rfl
  · apply False.elim
    obtain ⟨K,hK,hw⟩ := hg d hd
    apply h K hK
    intro f hf J B n
    obtain ⟨j,x,t,w⟩ := hw _ hf J B n
    have hu : d ∣ x-b := by
      rw [show x-b=x-a+(a-b) by omega]
      exact dvd_add w.base ((dvd_mul_right _ _).trans ha)
    exact ⟨j,x,t,w.mesh,hu,w.stride,w.large,w.price,w.cost,w.forward,w.late,w.back⟩
  · exact hg

/-- No hypothesized solution enters the statement: either a four
or the priced returns on every nested grid of the selected progression. -/
theorem permutation (f : ℕ ≃ ℤ) :
    HasMonotoneAP f 4 ∨ ∀ (r e : ℤ), 0 < e →
      ∃ b q s : ℤ, e ∣ b-r ∧ e ∣ q ∧ 0 < q ∧ (s=1 ∨ s= -1) ∧
        ∀ a : ℤ, q ∣ a-b → AllAt f.symm s a :=
  or_iff_not_imp_left.mpr fun h => grove f.symm.injective ((fourFree_iff f).mpr h)

/-- One sign works for every fixed modulus, multiplier, dyadic
divisibility demand, distance and time cut. -/
theorem light (hp : Function.Injective p) (h4 : FourFree p) (r : ℤ) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ ∀ d : ℤ, 0 < d → ∀ m J B n : ℕ,
      ∃ x t : ℤ, d ∣ x-r ∧ d*2^J ∣ t ∧ 0 < s*t ∧ (B:ℤ) < s*x ∧
        (m:ℤ)*(t*t) ≤ (s*x)*(logs (s*x).toNat : ℤ) ∧ n ≤ p (x+2*t) ∧ Tide.Desc p x t := by
  obtain ⟨s,hs,h⟩ := ray hp h4 r
  refine ⟨s,hs,fun d hd => ?_⟩
  obtain ⟨_,hk,hg⟩ := h d hd
  exact hg.light hk

end Erdos195.Branch

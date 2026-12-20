import Erdos195.EndpointOctave

/-! # The short unit-error conclusion on every ray, in lattice units -/

namespace Erdos195.Endpoint
open Chord

variable {p : Ranking}

theorem ray (hp : Function.Injective p) (h4 : FourFree p) (r : ℤ)
    {d : ℤ} (hd : d ≠ 0) (A N : ℕ) :
    let q := fun i : ℤ => p (r+d*i)
    ∃ k : ℕ, A ≤ k ∧ (∀ t : ℤ, 2^k ≤ t → N ≤ q t) ∧
      Miss q (2^k) (21*2^k) (price k) := by
  let q := fun i : ℤ => p (r+d*i)
  have hi := affine_inj hp r hd
  obtain ⟨B,hB⟩ := Erdos195.radius hi N
  obtain ⟨k,hk,h⟩ := octave hi (affine_fourFree h4 r d) (by decide : 0 < 1) (A+B+3)
  refine ⟨k,by omega,?_,?_⟩
  · intro t ht
    have hl := Nat.lt_two_pow_self (n := k)
    have ht' : (↑(2^k:ℕ):ℤ) ≤ t := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ht
    exact hB t (by omega)
  rcases h with h | h
  · have hh : 5 ≤ price k := by
      have h₁ := Nat.pow_le_pow_left (show 4 ≤ k+1 by omega) 2
      have h₂ : 0 < (Nat.log 2 (k+1)+1)^2 := by positivity
      exact (show 5 ≤ (k+1)^2 by omega).trans (Nat.le_mul_of_pos_right _ h₂)
    rw [Nat.cast_one, mul_one] at h
    exact h.widen le_rfl le_rfl (by exact_mod_cast hh)
  simpa only [Nat.cast_one, mul_one, one_mul] using h.miss

/-- If bounded hits cease, the even triple can be required to have
any given factor, while the perturbation remains **one**. -/
theorem abundant (hp : Function.Injective p) (h4 : FourFree p)
    {B : ℤ} (hn : ∀ U, ¬ Hit p B U 5) {m : ℕ} (hm : 0 < m) (A : ℕ) :
    ∃ k : ℕ, A ≤ k ∧ Rich p m k := by
  obtain ⟨k,hk,h⟩ := octave hp h4 hm (A+B.toNat)
  refine ⟨k,by omega,?_⟩
  rcases h with h | h
  · obtain ⟨x,y,z,w,hx,hy,hz,hw,ht,_,hr⟩ := h
    have hl : B ≤ (2:ℤ)^k := by
      have h₁ : k < (2:ℤ)^k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
      omega
    exact (hn _ (Hit.widen ⟨x,y,z,w,hx,hy,hz,hw,ht,hr⟩ hl le_rfl le_rfl)).elim
  exact h

end Erdos195.Endpoint

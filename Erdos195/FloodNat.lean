import Erdos195.Flood
import Erdos195.OutwardNat

/-! # The common-stride packing law on the natural numbers -/

namespace Erdos195.Flood

open Finset Tide

theorem natural {p : ℕ → ℕ} (hp : Function.Injective p)
    (h : ∀ a t : ℕ, 0 < t → p (a+3*t) < p (a+2*t) → p (a+2*t) < p (a+t) →
      p (a+t) < p a → False)
    {g : ℕ → ℝ} (h₀ : ∀ k, 0 ≤ g k) (hg : Summable g) (A : ℕ) :
    ∃ k ≥ A+18, ∃ j < k-18, g k * 2^k < 4*2^j ∧
      ∃ (t : ℕ) (E : Finset ℕ), 0 < t ∧ t%128 ≠ 0 ∧
        (∀ x ∈ E, ∀ y ∈ E, x%2^j = y%2^j → x = y) ∧
        (∀ x ∈ E, 2^k ≤ x ∧ x+2*(2^j*t) ≤ 9*2^k ∧
          p x < p (x+2^j*t) ∧ p (x+2^j*t) < p (x+2*(2^j*t))) ∧
        (g k)^2 * 2^k < 64*(E.card:ℝ) := by
  obtain ⟨q,hi,hb,he⟩ := Outward.extend hp h
  obtain ⟨k,hk,j,hj,hg',t,E,⟨ht,ht',hs,ha⟩,hc⟩ := ray hi hb h₀ hg A
  have hn (x : ℤ) (hx : x ∈ E) : (x.toNat:ℤ) = x :=
    Int.toNat_of_nonneg ((by positivity : (0:ℤ) ≤ 2^k).trans (ha x hx).1)
  have he' : (t.toNat:ℤ) = t := Int.toNat_of_nonneg ht.le
  refine ⟨k,hk,j,hj,hg',t.toNat,E.image Int.toNat,by omega,by omega,?_,?_,?_⟩
  · intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    have hh := congrArg (fun n : ℕ => (n:ℤ)) hxy
    simp only [Int.natCast_emod,Nat.cast_pow,Nat.cast_ofNat,hn a ha,hn b hb] at hh
    exact congrArg Int.toNat (hs a ha b hb hh)
  · intro x hx
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
    have hh := ha a ha'
    unfold Asc at hh
    rw [← hn a ha',← he'] at hh
    have ht₀ := he a.toNat
    have ht₁ := he (a.toNat+2^j*t.toNat)
    have ht₂ := he (a.toNat+2*(2^j*t.toNat))
    push_cast at ht₁ ht₂
    exact ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2.1,by omega,by omega⟩
  · rw [card_image_of_injOn]
    · exact hc
    · intro a ha b hb he
      rw [← hn a ha,← hn b hb,he]

end Erdos195.Flood

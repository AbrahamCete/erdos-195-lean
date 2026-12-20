import Erdos195.Wake
import Erdos195.TideNat

/-!
# Single-ray dichotomy with the original natural-number ranks

Neither part of the conclusion evaluates the clock at a negative argument.
Both time and space use the original units.
-/

namespace Erdos195.Wake
open Tide Finset

variable {p : ℕ → ℕ} {q : Ranking}

theorem restrict_rich (he : ∀ i : ℕ, q i = 2*p i) (h : Rich q) :
    Rich (fun x => p x.toNat) := by
  intro M A
  obtain ⟨j,r,E,ht,hx,hm,hd⟩ := h M A
  refine ⟨j,r,E,ht,hx,?_,hd⟩
  have eq (x : ℤ) (hx : 0 ≤ x) : q x = 2*p x.toNat := by
    simpa only [Int.toNat_of_nonneg hx] using he x.toNat
  have hh (x : ℤ) (hf : x ∈ E) : q x = 2*p x.toNat ∧
      q (x+2^j) = 2*p (x+2^j).toNat ∧ q (x+2*2^j) = 2*p (x+2*2^j).toNat := by
    have := (hx x hf).1
    have : 0 < (2:ℤ)^j := by positivity
    exact ⟨eq x (by omega),eq _ (by omega),eq _ (by omega)⟩
  rcases hm with hm|hm
  · left
    intro x h
    obtain ⟨hu,hv,hw⟩ := hh x h
    have := hm x h
    simp only [Asc] at this ⊢
    omega
  · right
    intro x h
    obtain ⟨hu,hv,hw⟩ := hh x h
    have := hm x h
    simp only [Desc] at this ⊢
    omega

private theorem lift_scale (he : ∀ i : ℕ, q i = 2*p i) (b k : ℕ) (hk : 2 ≤ k) :
    early (fun x => p x.toNat) k (k^(2^b:ℕ)) ≤ early q k (k^(2^(b+1):ℕ)) := by
  unfold early Outward.density
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply sum_le_sum
  intro i _
  simp only [Int.toNat_natCast,he]
  have hl : k^(2^b:ℕ) < k^(2^(b+1):ℕ) := by
    exact Nat.pow_lt_pow_right (by omega) (Nat.pow_lt_pow_right (by decide) (by omega))
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  rw [pow_succ'] at hh
  split_ifs <;> omega

/-- Only injectivity on the natural numbers is required. -/
theorem natural (hp : Function.Injective p) (h : NaturalFree p) :
    Rich (fun x => p x.toNat) ∨ Quiet {fun x => p x.toNat} := by
  obtain ⟨q,hi,hb,he⟩ := Tide.lift hp h
  have hh : ∀ r ∈ ({q} : Finset Ranking), Function.Injective r ∧ RayFree r := by
    simpa using And.intro hi hb
  rcases dichotomy _ hh with ⟨r,hr,hf⟩|hq
  · rw [mem_singleton.mp hr] at hf
    exact .inl (restrict_rich he hf)
  · right
    intro b ε hε L
    obtain ⟨J,hJ,hE⟩ := hq (b+1) ε hε L
    refine ⟨J,hJ,?_⟩
    intro r hr k hl hu
    rw [mem_singleton.mp hr]
    have ha : 2 ≤ tower J 0 := Nat.le_self_pow (by positivity) _
    exact (lift_scale he b k (ha.trans hl)).trans_lt (hE q (mem_singleton_self _) k hl hu)

end Erdos195.Wake

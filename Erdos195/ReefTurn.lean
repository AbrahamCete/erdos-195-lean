import Erdos195.ReefBank

/-! # Exact signed odd steps on a guided column -/

namespace Erdos195.Reef
open Beacon Chord Tide

def credit (N : ℕ) := allowance N + (2*N+200)

variable {N : ℕ} {a : Guide N} {p : Ranking} {x W : ℤ}

private theorem positive (a : Guide N) (hp : Function.Injective p) (h4 : FourFree p)
    (h : ¬Quiet p a W) :
    ∃ (j : ℕ) (x z : ℤ), 0 < z ∧ z ≤ alphabet N ∧ z%2 = 1 ∧ a.cost j x ≤ credit N ∧
      W ≤ x ∧ 2^N*(z*2^j) ≤ x ∧ Desc p x (z*2^j) := by
  have he : ¬∀ (k : ℕ) (x z : ℤ), 0 < z → z ≤ alphabet N → a.cost k x ≤ allowance N →
      W ≤ x → 2^N*(2^k*z) ≤ x → ¬Desc p x (2^k*z) := fun hs => h ⟨hp,h4,hs⟩
  push Not at he
  obtain ⟨k,x,z,hz,hu,hc,hw,hl,hr⟩ := he
  obtain ⟨i,u,hi,hu',hv,⟨t,ht⟩,eq⟩ := decompose (B := 2*N+200) hz hu
  have hq : u*2^(k+i)=2^k*z := by rw [eq,pow_add];ring
  refine ⟨k+i,x,u,hu',hv.trans hu,by omega,?_,hw,by rwa [hq],by rwa [hq]⟩
  exact (a.grow k i x).trans (Nat.add_le_add hc hi)

/-- Arbitrary physical distance from the origin. No implication about
the time order between the two rays is assumed beyond `FourFree`. -/
theorem turn (a : Guide N) (hp : Function.Injective p) (h4 : FourFree p) (hW : 0 ≤ W) :
    ∃ (j : ℕ) (x z : ℤ), |z| ≤ alphabet N ∧ z%2=1 ∧ a.cost j x ≤ credit N ∧
      W ≤ |x| ∧ 0 < x*z ∧ 2^N*|z*2^j| ≤ |x| ∧ Desc p x (z*2^j) := by
  by_cases he : Quiet p a W
  · obtain ⟨j,x,z,hz,hu,ho,hc,hw,hl,hr⟩ :=
      positive a.rev (rev_inj hp) (Surge.reverse_free h4) (fun hw => clash he hw hW)
    have hx : 0 < x := lt_of_lt_of_le (by positivity) hl
    refine ⟨j,-x,-z,by rwa [abs_neg,abs_of_pos hz],by omega,hc,by rwa [abs_neg,abs_of_pos hx],
      by rw [neg_mul_neg];exact mul_pos hx hz,?_,?_⟩
    · rwa [neg_mul,abs_neg,abs_of_pos (by positivity : 0 < z*2^j),abs_neg,abs_of_pos hx]
    simpa only [Desc,rev,neg_mul,mul_neg,neg_add] using hr
  obtain ⟨j,x,z,hz,hu,ho,hc,hw,hl,hr⟩ := positive a hp h4 he
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hl
  exact ⟨j,x,z,by rwa [abs_of_pos hz],ho,hc,by rwa [abs_of_pos hx],mul_pos hx hz,
    by rwa [abs_of_pos (by positivity : 0 < z*2^j),abs_of_pos hx],hr⟩

end Erdos195.Reef

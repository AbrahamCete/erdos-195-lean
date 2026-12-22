import Erdos195.JettyBank
import Erdos195.SurfOdd

/-! # One absolute alphabet for sub-square-root returns in the thin tree -/

namespace Erdos195.Jetty
open Swell Tide Beacon Chord

/-- Cost allowance after extracting the entire dyadic part of a step. -/
def credit := bound + 700

variable {a : Reef.Guide 40} {p : Ranking} {x r : ℤ} {L : ℕ}

private theorem positive (hp : Function.Injective p) (h4 : FourFree p) (hL : 0 < L)
    (h : ¬Blank p a L) :
    ∃ (j : ℕ) (x z : ℤ), 0 < z ∧ z ≤ 2^700 ∧ a.cost j x ≤ bound ∧
      0 < x ∧ (L:ℤ)*gear j*(z*2^j) ≤ x ∧ Desc p x (z*2^j) := by
  have he : ¬∀ (k : ℕ) (x z : ℤ), 0 < z → z ≤ 2^700 → a.cost k x ≤ bound →
      (L:ℤ)*gear k*(z*2^k) ≤ x → ¬Desc p x (z*2^k) := fun hs => h ⟨hp,h4,hs⟩
  push Not at he
  obtain ⟨j,x,z,hz,hb,hc,hl,hr⟩ := he
  have hg : 0 < gear j := gentle.1 _
  exact ⟨j,x,z,hz,hb,hc,lt_of_lt_of_le (by positivity) hl,hl,hr⟩

private theorem signed (ha : Rich a) (hp : Function.Injective p) (h4 : FourFree p)
    (hL : 0 < L) :
    ∃ (j : ℕ) (x z : ℤ), |z| ≤ 2^700 ∧ a.cost j x ≤ bound ∧ Shoal.core p gear z L j x := by
  by_cases he : Blank p a L
  · obtain ⟨j,x,z,hz,hb,hc,hx,hl,hr⟩ := positive (rev_inj hp) (Surge.reverse_free h4)
      hL (fun hw => clash ha he hw)
    refine ⟨j,-x,-z,by rwa [abs_neg,abs_of_pos hz],hc,by rw [neg_mul_neg];exact mul_pos hx hz,?_,?_⟩
    · rwa [neg_mul,abs_neg,abs_of_pos (by positivity : 0 < z*2^j),abs_neg,abs_of_pos hx]
    simpa only [Desc,rev,neg_mul,mul_neg,neg_add] using hr
  obtain ⟨j,x,z,hz,hb,hc,hx,hl,hr⟩ := positive hp h4 hL he
  exact ⟨j,x,z,by rwa [abs_of_pos hz],hc,mul_pos hx hz,
    by rwa [abs_of_pos (by positivity : 0 < z*2^j),abs_of_pos hx],hr⟩

theorem turn (ha : Rich a) (hp : Function.Injective p) (h4 : FourFree p) (L : ℕ) :
    ∃ (j : ℕ) (x z : ℤ), |z| ≤ 2^700 ∧ z%2 = 1 ∧ a.cost j x ≤ credit ∧
      Shoal.core p gear z L j x := by
  obtain ⟨k,x,z,hz,hc,hh⟩ := signed ha hp h4 (show 0 < L*2^(2*700)+1 by omega)
  obtain ⟨u,i,hu,hi,h⟩ := Surf.odd_core (right_ne_zero_of_mul hh.1.ne') hz hh
  obtain ⟨he,ho⟩ := Surf.mem_keys.mp hu
  exact ⟨k+i,x,u,he,ho,(a.grow k i x).trans (Nat.add_le_add hc hi),h⟩

end Erdos195.Jetty

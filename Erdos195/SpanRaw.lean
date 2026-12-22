import Erdos195.SpanCost
import Erdos195.SpanQuiet

/-! # The sub-square-root return theorem

Failure would fund the comparison certificates on both sides on every
dyadic progression. The returning tree and its price amortisation then
contradict properness of the ranking.
-/

namespace Erdos195.Span
open Branch Surge Tide

private def Dry (p : Ranking) (K : ℕ) (L : ℤ) (a : ℕ → ℕ) :=
  ∀ (j : ℕ) (z t : ℤ), 0 < z*t → 2^j ∣ t → Short K |z| (L*2^(a j)*|t|) → ¬ Desc p z t

variable {p : Ranking} {K : ℕ} {a : ℕ → ℕ} {L : ℤ}

private theorem Dry.rev (h : Dry p K L a) : Dry (Beacon.rev p) K L a := by
  intro j z t he hd hc hr
  apply h j (-z) (-t) (by rwa [neg_mul_neg]) (dvd_neg.mpr hd) (by rwa [abs_neg,abs_neg])
  simpa only [Desc,Beacon.rev,neg_add,mul_neg] using hr

private theorem Dry.ample (h : Dry p K L a)
    (hp : Function.Injective p) (h4 : FourFree p) (hk : threshold ≤ K)
    (ha : Cheap a) (hL : 1 ≤ L) : Ample p (account (8*K) (2*10^23*L) ha) := by
  intro j r x hx
  have hc := (charge (K := 8*K) ha (by positivity : 0 < 2*10^23*L) j).trans hx
  rw [mul_assoc (2*10^23) L,show 4*(8*K)=32*K by omega] at hc
  have h₀ : 0 < 2^j*x+r := lt_of_lt_of_le (by positivity) hc
  have h₁ : 0 < L*2^(a j) := by positivity
  apply cover hp h4 hk rfl (by omega) h₁ hc
  intro z t hz ht hd hs
  exact h j z t (mul_pos (by omega) ht) hd (by rwa [abs_of_pos (by omega : 0 < z),abs_of_pos ht])

/-- For *every* summable logarithmic price and *every* multiplier. -/
theorem raw (hp : Function.Injective p) (h4 : FourFree p) (hk : threshold ≤ K)
    (ha : Cheap a) (hL : 1 ≤ L) :
    ∃ (j : ℕ) (z t : ℤ), 0 < z*t ∧ 2^j ∣ t ∧
      Short K |z| (L*2^(a j)*|t|) ∧ Desc p z t := by
  have hn : ¬ Dry p K L a := by
    intro h
    exact breakdown hp h4 (show 10^26 ≤ (account (8*K) (2*10^23*L) ha).scale from
      le_add_of_nonneg_right (by positivity)) (h.ample hp h4 hk ha hL)
      (h.rev.ample (Beacon.rev_inj hp) (reverse_free h4) hk ha hL)
  unfold Dry at hn
  push Not at hn
  exact hn

end Erdos195.Span

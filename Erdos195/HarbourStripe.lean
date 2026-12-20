import Erdos195.HarbourSurvivor

/-!
# A single stripe with no small representative

In absolute value the quotients of the first and third points are
odd; the quotients of the second and fourth points are even. This is
also true of negative progressions, without a zero-residue exception.
-/

namespace Erdos195.Harbour

open Sieve Ray Island

def Stripe (M k : ℕ) (b c : ℤ) := ∃ v w r : ℤ, v%2 = 0 ∧ w%2 = 1 ∧
  M < r ∧ r+(M:ℤ) < 2^k ∧ (b.natAbs:ℤ) = 2^k*v+r ∧ (c.natAbs:ℤ) = 2^k*w+r

namespace Run.Survivor

variable {u g : ℕ → ℕ} {T : ℕ} {p : Run u g T} {i k : ℕ} {a b : ℤ}
  (h : p.Survivor i k a b)

include h

theorem clear {r w : ℤ} (hr : 0 ≤ r) (hr' : r < 2^k)
    (hw : 2*b-a = 2^k*w+r) (n : ℤ) : (p.R i).M < (2^k*n+r).natAbs := by
  by_contra! hz
  have hf := h.split.third.bit_fast h.before
  have hs := (p.R i).slow _ hz k h.high
  rw [hw,key_at] at hf
  rw [key_at] at hs
  simp only [decide_eq_true_eq,decide_eq_false_iff_not,not_not] at hf hs
  have hp : w%2 ≠ n%2 := fun he => hs (he.symm.trans hf)
  apply h.clean _ hz
  rw [hw]
  exact ⟨⟨r,w,n,hr,hr',hp,rfl,rfl⟩,(code_split _ _ _ hp).mpr hf⟩

theorem stripe : Stripe (p.R i).M k b (2*b-a) := by
  obtain ⟨r,w,v,hr,hr',hp,hw,hv⟩ := h.split.third
  have lo : ((p.R i).M:ℤ) < r := by
    have := h.clear hr hr' hw 0
    rw [mul_zero,zero_add] at this
    omega
  have hi : r+((p.R i).M:ℤ) < 2^k := by
    have := h.clear hr hr' hw (-1)
    rw [mul_neg_one] at this
    omega
  have hb := h.before
  rw [hw,hv,code_split _ _ _ hp] at hb
  unfold bit at hb
  rw [Int.emod_eq_of_lt hr hr',Int.ediv_eq_zero_of_lt hr hr',sub_zero,
    (p.R i).high k h.high] at hb
  rcases h.outward with ⟨he,ha,hab⟩ | ⟨he,hab,ha⟩
  · rw [outer,ite_eq_left he,ite_eq_right (by omega)] at hb
    exact ⟨v,w,r,by omega,by omega,lo,hi,by omega,by omega⟩
  · rw [outer,ite_eq_right (by omega),ite_eq_right (by omega)] at hb
    refine ⟨-v-1,-w-1,2^k-r,by omega,by omega,by omega,by omega,?_,?_⟩
    · rw [mul_sub,mul_neg,mul_one]
      omega
    · rw [mul_sub,mul_neg,mul_one]
      omega

end Run.Survivor

end Erdos195.Harbour

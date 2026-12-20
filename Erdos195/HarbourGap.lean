import Erdos195.HarbourStripe

/-! # A strict buffer larger than one dyadic step on both sides -/

namespace Erdos195.Harbour

open Sieve Ray Island

/-- All four points are on the same strict ray, in order away from 0. -/
def Out (a b : ℤ) := (0 < a ∧ a < b) ∨ (b < a ∧ a < 0)

def rim (x : ℤ) := 2^x.natAbs.log2

structure Gap (M k : ℕ) (a b : ℤ) : Prop where
  start : 2^k + M < a.natAbs
  below : b.natAbs + 2^k + M < rim (2*b-a)
  above : rim (2*b-a) + 2^k + M < (2*b-a).natAbs

variable {a b c : ℤ} {k M : ℕ}

theorem ceiling (x : ℤ) : x.natAbs < 2*rim x := by
  rcases eq_or_ne x.natAbs 0 with hz | hz
  · simp [rim,hz]
  · unfold rim
    rw [mul_comm,← pow_succ]
    exact (Nat.log2_lt hz).mp (Nat.lt_succ_self _)

theorem to_rim (h : ¬Stable c b) : b.natAbs < rim c := by
  unfold Stable at h
  push Not at h
  obtain ⟨t,ht,hu⟩ := h
  have hc : c.natAbs ≠ 0 := by omega
  exact ht.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) ((Nat.le_log2 hc).mpr hu))

private theorem first_bound {v w r : ℤ} (ha : Out a b) (hv : v%2 = 0)
    (hw : w%2 = 1) (lo : M < r) (hi : r+(M:ℤ) < 2^k)
    (hb : (b.natAbs:ℤ) = 2^k*v+r) (hc : ((2*b-a).natAbs:ℤ) = 2^k*w+r) :
    2^k+M < a.natAbs := by
  have he : (a.natAbs:ℤ) = 2^k*(2*v-w)+r := by
    rw [mul_sub,mul_left_comm (2^k:ℤ)]
    rcases ha with h | h <;> omega
  have hg : 1 ≤ 2*v-w := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (show 2*v-w ≤ -1 by omega)
      (show 0 ≤ (2:ℤ)^k by positivity)
    rw [mul_neg_one] at this
    omega
  have := mul_le_mul_of_nonneg_left hg (show 0 ≤ (2:ℤ)^k by positivity)
  rw [mul_one] at this
  have hh : (2:ℤ)^k+M < (a.natAbs:ℤ) := by omega
  exact_mod_cast hh

theorem gaps (ha : Out a b) (hs : Stripe M k b (2*b-a)) (h : ¬Stable (2*b-a) b) :
    Gap M k a b := by
  obtain ⟨v,w,r,hv,hw,lo,hi,hb,hc⟩ := hs
  have hf := first_bound ha hv hw lo hi hb hc
  have ht := to_rim h
  have h₀ : a.natAbs < b.natAbs := by rcases ha with h | h <;> omega
  have hk : k < (2*b-a).natAbs.log2 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by change _ < rim _; omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk
  let d : ℤ := 2^j
  have he : (rim (2*b-a):ℤ) = 2^k*(2*d) := by
    unfold rim d
    rw [hj,pow_add,pow_succ]
    push_cast
    ring
  have hp : (0:ℤ) ≤ 2^k := by positivity
  have hu : rim (2*b-a) ≤ (2*b-a).natAbs := Nat.log2_self_le (by
    rcases ha with h | h <;> omega)
  have hl : v < 2*d := by
    by_contra! h'
    have := mul_le_mul_of_nonneg_left h' hp
    omega
  have hh : 2*d ≤ w := by
    by_contra! h'
    have := mul_le_mul_of_nonneg_left (show w ≤ 2*d-1 by omega) hp
    rw [mul_sub,mul_one] at this
    omega
  have h₁ := mul_le_mul_of_nonneg_left (show v+2 ≤ 2*d by omega) hp
  have h₂ := mul_le_mul_of_nonneg_left (show 2*d+1 ≤ w by omega) hp
  rw [mul_add,mul_two] at h₁
  rw [mul_add,mul_one] at h₂
  have h₃ : (b.natAbs:ℤ) + 2^k + M < rim (2*b-a) := by omega
  have h₄ : (rim (2*b-a):ℤ) + 2^k + M < (2*b-a).natAbs := by omega
  exact ⟨hf,by exact_mod_cast h₃,by exact_mod_cast h₄⟩

end Erdos195.Harbour

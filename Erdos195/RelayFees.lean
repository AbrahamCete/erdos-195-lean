import Erdos195.RelayCost

/-! # The uniform cost of comparison, independent of the height -/

namespace Erdos195.Inward

open Direction

namespace Screen

variable {R : RelationZ} {u : ℤ → ℤ} {d V L J H x y a q g f : ℤ} {K : ℕ}

theorem strip_big (K : ℕ) (hJ : 0 ≤ J) :
    1000 ≤ strip K J ∧ 4*J ≤ strip K J := by
  have hh := span_min K
  have he := mul_le_mul_of_nonneg_left (show 4000 ≤ 4*span K by omega)
    (show 0 ≤ 1+2*J by omega)
  unfold strip; omega

theorem fee_pos (K : ℕ) (hJ : 0 ≤ J) : 1000 ≤ fee K J := by
  have := strip_big K hJ
  exact this.1.trans (le_mul_of_one_le_left (by omega) (by unfold rate; omega))

private theorem scaled_cost (K : ℕ) (hd : 0 < d) (hq : 0 < q)
    {U : ℤ} (hy : d*(y-x) ≤ 15*U)
    (hm : q*span K*span K ≤ 4*(y-x)) :
    rate K*(d*q)*(4*span K) ≤ U := by
  have he := span_min K
  have hp := mul_pos hd hq
  have hr := mul_pos hp (by omega : 0 < span K)
  have hc := mul_le_mul_of_nonneg_right (span_big K) hr.le
  have hs := mul_le_mul_of_nonneg_left hm hd.le
  rw [show d*(q*span K*span K) = span K*(d*q*span K) by ring,
    show d*(4*(y-x)) = 4*(d*(y-x)) by ring] at hs
  rw [show rate K*(d*q)*(4*span K) = 4*(rate K*(d*q*span K)) by ring]
  rw [mul_assoc (256:ℤ)] at hc
  have := mul_pos (show 0 < rate K by unfold rate; omega) hr
  omega

private theorem menu (K : ℕ) (hg : 0 < g) (hl : g ≤ L)
    (k : ℕ) (t : ℤ) (hp : 0 < t) (hu : t ≤ 112000*(4*span K)) :
    ThinStep (width K L) (2*g*4^k*t) := by
  refine ⟨2*k,2*g*t,?_,?_⟩
  · rw [abs_of_pos (by positivity)]
    rw [width,mul_assoc (1+2*L)]
    exact mul_le_mul (by omega) hu (by omega) (by omega)
  · rw [pow_mul]
    ring

theorem deck (s : Screen R u d V K L) (ht : 2*V ≤ u x)
    (hl : J ≤ L) (hc : fee K J*d ≤ u x)
    (hg : 0 < g) (hb : g ≤ J) (hu : u y ≤ 16*u x) :
    Relay.Deck R x y (2*g) (span K) := by
  have hh := span_min K
  have hs := s.step
  constructor
  · intro a ha
    apply s.stripe ht ha (by omega) (by omega)
    · apply le_trans _ hc
      unfold fee strip
      rw [show rate K*(d*(2*g))*(4*span K) = rate K*(2*g*(4*span K))*d by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by omega) (by omega))
        (by unfold rate; omega)) hs.le
    · simpa only [pow_zero,mul_one] using menu K hg (hb.trans hl) 0
  · intro a ha k hk
    apply s.stripe ht ha (by omega) (by positivity)
    · have he := s.add x (y-x)
      rw [show x+(y-x) = y by omega] at he
      exact scaled_cost K hs (by positivity) (by omega) hk
    · exact menu K hg (hb.trans hl) k

end Screen
end Erdos195.Inward

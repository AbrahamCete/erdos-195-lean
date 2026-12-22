import Erdos195.GaleRow

/-! # Charging the visited-site difference to a set of hit lanes -/

namespace Erdos195.Gale
open Erdos195.Squall Finset

/-- Each failure at any subdivision uses a point of the same residue. -/
def Waiver (p : Ranking) (T k a R D : ℕ) (E : Finset ℕ) :=
  ∀ d j r : ℕ, D ∣ d → 0 < d → R = d*2^j → r < d →
    ¬Patch (sub p (↑(a+r:ℕ)) d) T k (2^j) → (seen E d (a+r)).Nonempty

variable {p : Ranking} {T k j a R D d r : ℕ} {E : Finset ℕ}

theorem lane_tally (p : Ranking) (T a d m i : ℕ) :
    lane (tick p blank T) (a+d*m*i) d m = tally (sub p a d) T m i := by
  unfold lane tally count
  apply sum_congr rfl
  intro u _
  have hz : ↑(a+d*m*i+d*u:ℕ) = (a:ℤ)+↑(m*i+u:ℕ)*d := by push_cast;ring
  apply Int.ofNat_inj.mp
  rw [tick_paint,tick_paint,paint.sub,hz]

theorem Waiver.lane_cost (w : Waiver p T k a R D E)
    (hj : j ≤ k) (hd : 0 < d) (he : R=d*2^j) (hr : r < d) (hd' : D ∣ d) :
    lane (tick p blank T) (a+r) d (2^j) ≤
      lane (tick p blank T) (a+R+r) d (2^j) + (1+j*#(seen E d (a+r))) := by
  induction j generalizing d r with
  | zero =>
    simp only [pow_zero,lane,sum_range_one,mul_zero,add_zero,zero_mul]
    exact tick_le.trans (by omega)
  | succ j ih =>
    by_cases h : Patch (sub p (↑(a+r:ℕ)) d) T k (2^(j+1))
    · have h' := Patch.tally h hj
      rw [←lane_tally,←lane_tally,mul_zero,add_zero,mul_one,←he,
        add_right_comm a r R] at h'
      omega
    have h' : R=(d*2)*2^j := by rw [he,pow_succ];ring
    have ht := card_pos.mpr (w d _ r hd' hd he hr h)
    have e₁ := ih (d := d*2) (r := r) (by omega) (by omega) h' (by omega)
      (dvd_mul_of_dvd_left hd' _)
    have e₂ := ih (d := d*2) (r := r+d) (by omega) (by omega) h' (by omega)
      (dvd_mul_of_dvd_left hd' _)
    rw [pow_succ,lane.halves,lane.halves (a := a+R+r),add_assoc a r d,add_assoc (a+R) r d]
    have hu := Nat.mul_le_mul_left j (seen.split E (a+r) hd)
    rw [mul_add,add_assoc a r d] at hu
    rw [Nat.succ_mul]
    omega

theorem Waiver.row (w : Waiver p T k a R D E)
    (hj : j ≤ k) (hd : 0 < D) (he : R=D*2^j) :
    count (tick p blank T) a R ≤ count (tick p blank T) (a+R) R + D + j*E.card := by
  have hh (r) (hr : r ∈ range D) := w.lane_cost hj hd he (mem_range.mp hr) dvd_rfl
  conv => lhs;rw [he,count.split]
  apply (sum_le_sum hh).trans
  rw [sum_add_distrib,←count.split,sum_add_distrib,sum_const,card_range,smul_eq_mul,
    mul_one,←Finset.mul_sum,←he,←add_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (seen.sum D E a)) _

end Erdos195.Gale

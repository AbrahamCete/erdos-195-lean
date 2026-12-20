import Erdos195.FloodSites

/-!
# One depth carries a quadratic share

Different scales have different packing capacities. Keeping their
geometric weights avoids paying for the number of layers.
-/

namespace Erdos195.Flood
open Tide Finset

private theorem fine (w : Board) (q n H : ℕ)
    (h : ∀ i < n, 2^(q+i)*(spots w (q+i)).card ≤ H) :
    2^q*(∑ i ∈ range n, (spots w (q+i)).card) ≤ 2*H := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    have hh := ih (q+1) (fun i hi => by
      rw [show q+1+i=q+(i+1) by omega]
      exact h (i+1) (by omega))
    have ht := h 0 (by omega)
    simp only [add_zero] at ht
    rw [pow_succ',mul_assoc] at hh
    rw [sum_range_succ',add_zero,mul_add]
    rw [show (∑ i ∈ range n, (spots w (q+(i+1))).card) =
      ∑ i ∈ range n, (spots w (q+1+i)).card from
        sum_congr rfl fun i _ => by rw [show q+(i+1)=q+1+i by omega]]
    omega

theorem scale (w : Board) (m : ℕ) (hp : 0 < pressure w m) :
    ∃ j < m, pressure w m < 4*2^j ∧
      (pressure w m)^2 < 16*(2^j*(spots w j).card) := by
  let P := pressure w m
  let q := Nat.log 2 (P/2+1)
  have hlo : 2^q ≤ P/2+1 := Nat.pow_log_le_self _ (by omega)
  have hhi : P < 4*2^q := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (P/2+1)
    rw [pow_succ'] at this
    unfold q
    omega
  have hc : P < 2^m := coarse w m
  have hqm : q < m := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by
    change 0 < P at hp
    omega)
  obtain ⟨i,hi,ht⟩ := exists_max_image (range (m-q))
    (fun t => 2^(q+t)*(spots w (q+t)).card)
    (nonempty_range_iff.mpr (by omega))
  let j := q+i
  have hj : j < m := by have := mem_range.mp hi; unfold j; omega
  have hh := fine w q (m-q) (2^j*(spots w j).card)
    (fun i hi => ht i (mem_range.mpr hi))
  have he : P = pressure w q + ∑ i ∈ range (m-q), (spots w (q+i)).card := by
    unfold P pressure
    rw [← sum_range_add,Nat.add_sub_of_le hqm.le]
  have hb := coarse w q
  have hl := Nat.mul_le_mul_left (2^q) (show P ≤
      2*(∑ i ∈ range (m-q), (spots w (q+i)).card) by omega)
  rw [mul_left_comm] at hl
  have hg := Nat.mul_lt_mul_of_pos_right hhi hp
  have hu : 2^q ≤ 2^j := Nat.pow_le_pow_right (by decide) (by unfold j; omega)
  refine ⟨j,hj,hhi.trans_le (Nat.mul_le_mul_left _ hu),?_⟩
  rw [mul_assoc] at hg
  rw [pow_two]
  exact hg.trans_le (by change 4*(2^q*P) ≤ _; omega)

end Erdos195.Flood

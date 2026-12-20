import Erdos195.Kraft
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The reciprocal series and the available binary code space -/

namespace Erdos195.Thin

open Finset

/-- Divergence is unchanged by replacing a positive gauge G by G+1.
The +1 also accommodates gauges that vanish. -/
def Capacity (G : ℕ → ℕ) : Prop :=
  ¬ Summable fun h : ℕ => 1 / ((G (2^h) : ℝ) + 1)

namespace Coding

variable {G : ℕ → ℕ}

noncomputable def fee (G : ℕ → ℕ) (h : ℕ) : ℝ :=
  1 / ((G (100*scale h) : ℝ) + 1)

theorem shifted (hg : Monotone G) (hG : Capacity G) : ¬ Summable (fee G) := by
  intro h
  let f (i : ℕ) := 1 / ((G (2^i) : ℝ) + 1)
  have he (m i : ℕ) : f (16*m+i+16) ≤ fee G m := by
    have hu : 100*scale m ≤ 2^(16*m+i+16) := by
      calc
        _ ≤ 2^(16*m+7) := by rw [pow_add]; unfold scale; omega
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr (hg hu)) _)
  have bound (m : ℕ) :
      ∑ i ∈ range (16*m), f (i+16) ≤ 16 * ∑ i ∈ range m, fee G i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,sum_range_add,sum_range_succ _ m,mul_add]
      apply add_le_add ih
      calc
        _ ≤ ∑ _ ∈ range 16, fee G m := sum_le_sum (fun i _ => he m i)
        _ = _ := by simp
  apply hG
  apply (summable_nat_add_iff (f := f) 16).mp
  apply summable_of_sum_range_le (c := 16 * ∑' i, fee G i) (fun _ => by unfold f; positivity)
  intro n
  exact le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : n ≤ 16*n))
    (fun _ _ _ => by unfold f; positivity)) ((bound n).trans (mul_le_mul_of_nonneg_left
      (h.sum_le_tsum _ (by intros; unfold fee; positivity)) (by norm_num)))

/-- Extra padding s reserves the path of a previously used integer. -/
def demand (G : ℕ → ℕ) (s h : ℕ) : ℕ :=
  s + 11 + Nat.log 2 (G (100*scale h) + 1)

theorem demand_mono (hg : Monotone G) (s : ℕ) : Monotone (demand G s) := by
  intro i j hij
  have hv : scale i ≤ scale j := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.add_le_add_left (Nat.log_mono_right
    (Nat.add_le_add_right (hg (Nat.mul_le_mul_left 100 hv)) _)) _

theorem sufficient (G : ℕ → ℕ) (s h : ℕ) :
    1024 * ((s+1) * (G (100*scale h) + 1)) ≤ 2^demand G s h := by
  let F := G (100*scale h) + 1
  calc
    _ ≤ 2^10 * (2^s * 2^((Nat.log 2 F).succ)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.lt_two_pow_self (n := s))
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) F).le)
    _ = _ := by
      rw [← pow_add,← pow_add]
      congr 1
      unfold demand F
      omega

theorem price (G : ℕ → ℕ) (s h : ℕ) :
    fee G h ≤ (2:ℝ)^(s+11) * (1 / (2:ℝ)^demand G s h) := by
  unfold fee demand
  rw [pow_add (2:ℝ) (s+11) (Nat.log 2 _),mul_one_div]
  refine le_trans (b := 1 / (2:ℝ)^(Nat.log 2 (G (100*scale h)+1))) ?_ ?_
  · apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero (G (100*scale h)))
  · exact le_of_eq (by field_simp)

theorem unbounded (hg : Monotone G) (hG : Capacity G) (s l : ℕ) :
    ∃ u : ℕ, l < u ∧ 2^(demand G s u) ≤ credit (demand G s) (demand G s u) l u := by
  let d := demand G s
  have hd := demand_mono hg s
  have hn : ¬ Summable fun i : ℕ => 1 / (2:ℝ)^d i := by
    intro hs
    exact shifted hg hG ((hs.mul_left ((2:ℝ)^(s+11))).of_nonneg_of_le
      (by intros; unfold fee; positivity) (price G s))
  have hs : ∃ n : ℕ, 1 < ∑ i ∈ range n, (1 / (2:ℝ)^d (i+l)) := by
    by_contra! h
    exact hn ((summable_nat_add_iff  l).mp
      (summable_of_sum_range_le (fun _ => by positivity) h))
  obtain ⟨n,h⟩ := hs
  have hu : 1 < ∑ i ∈ Ico l (l+n), (1 / (2:ℝ)^d i) := by
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    simpa only [add_comm l] using h
  have ht := mul_lt_mul_of_pos_left hu (by positivity : 0 < (2:ℝ)^d (l+n))
  rw [mul_one,mul_sum] at ht
  have he : (2:ℝ)^d (l+n) < (credit d (d (l+n)) l (l+n) : ℝ) := by
    convert ht using 1
    unfold credit
    push_cast
    apply sum_congr rfl
    intro i hi
    have hu' : d i ≤ d (l+n) := hd (mem_Ico.mp hi).2.le
    rw [mul_one_div,eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel hu']
  have hc : 2^d (l+n) < credit d (d (l+n)) l (l+n) := by exact_mod_cast he
  exact ⟨l+n,credit.pos (lt_trans (by positivity) hc),hc.le⟩

end Coding
end Erdos195.Thin

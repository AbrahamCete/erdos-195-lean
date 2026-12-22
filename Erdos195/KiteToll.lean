import Erdos195.KiteLedger

/-! # Summability rather than merely a fixed aperture -/

namespace Erdos195.Kite

open Finset

variable {σ S T s z : ℤ} {q r : Ranking} {g : ℕ → ℤ}

theorem Ledger.cap (h : Ledger σ T S q r g)
    (a : Track σ T s q) (b : Track σ T z r)
    (x : Mark q s) (y : Mark r z) (u : s ≤ S) (v : z ≤ S)
    (n : ℕ) :
    ∑ i ∈ range n, Cost S T g i ≤ 40000*(S:ℝ)*S := by
  obtain ⟨k,l,i,j,d⟩ := h.run a b x y u v n
  have w : 1 ≤ (3:ℤ)^n := one_le_pow₀ (by decide)
  have f := (a.bounds w i).2.2
  have o := (b.bounds w j).2.2
  have b : k+l ≤ 4*S*3^n := by
    have d : 0 ≤ (3:ℤ)^n := by omega
    nlinarith only [f,o,mul_le_mul_of_nonneg_right u d,mul_le_mul_of_nonneg_right v d]
  have c : (k:ℝ)+l ≤ 4*(S:ℝ)*3^n := by exact_mod_cast b
  have t : 0 < (S:ℝ) := by
    have e : 0 < S := by have := a.tall;have := a.high;omega
    exact_mod_cast e
  refine le_trans d ((div_le_iff₀ (by positivity)).mpr ?_)
  nlinarith only [mul_le_mul_of_nonneg_left c t.le]

theorem geometric (n : ℕ) : ∑ i ∈ range n, (1/(3:ℝ))^i ≤ 2 := by
  have h : ∑ i ∈ range n, (1/(3:ℝ))^i + (1/3)^n*2 ≤ 2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ,pow_succ]
      linarith [show 0 ≤ (1/(3:ℝ))^n by positivity]
  exact le_trans (le_add_of_nonneg_right (by positivity)) h

theorem refund (S T : ℤ) (g : ℕ → ℤ) (n : ℕ) :
    (g n:ℝ)/3^n = 3*Cost S T g n + 10000*S*((T:ℝ)+1)*(1/3)^n := by
  unfold Cost
  rw [div_pow,pow_succ,one_pow]
  field_simp
  ring

/-- An upper and a lower *shifted* clock are not mixed: either the
two clocks face each other, or the same lower clock may be used twice. -/
theorem Ledger.sum (h : Ledger σ T S q r g) : Summable fun n : ℕ => (g n:ℝ)/3^n := by
  obtain ⟨s,a,x,u⟩ := h.left
  obtain ⟨z,b,y,v⟩ := h.right
  let C := 10000*S*((T:ℝ)+1)
  have t := a.tall
  have e : 0 < T := by omega
  have f : 0 < S := by have := a.high;omega
  have o : 0 < C := by dsimp [C];positivity
  refine summable_of_sum_range_le (c := 3*(40000*(S:ℝ)*S)+C*2) (fun n => ?_) (fun n => ?_)
  · have := (h.bound n).1
    positivity
  simp_rw [refund S T g,sum_add_distrib,← mul_sum]
  have l := h.cap a b x y u v n
  exact add_le_add (by gcongr) (mul_le_mul_of_nonneg_left (geometric n) o.le)

end Erdos195.Kite

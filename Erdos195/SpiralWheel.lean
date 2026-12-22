import Erdos195.SpiralRoot

/-!
# Charge bad iterated comparisons to the underlying permutation
-/

namespace Erdos195.Spiral
open Finset AddChar ZMod Ripple
open scoped BigOperators
noncomputable section

variable {N : ℕ} [NeZero N] {F : ZMod N → ZMod N} (p : ZMod N → ℕ)

theorem power_charge (hf : Function.Bijective F) (i : ℕ) :
    (debt p F^[i]).card ≤ i * (debt p F).card := by
  induction i with
  | zero => simp [debt]
  | succ i ih =>
    let S := (debt p F^[i+1]).filter (fun x => p (F^[i] x) ≥ p x)
    have b : S.card ≤ (debt p F).card := by
      refine card_le_card_of_injOn F^[i] ?_ (hf.iterate i).injective.injOn
      intro x hx
      obtain ⟨l,u⟩ := mem_filter.mp hx
      have l' := (mem_filter.mp l).2
      rw [Function.iterate_succ_apply'] at l'
      exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le l' u⟩
    have h : debt p F^[i+1] ⊆ debt p F^[i] ∪ S := by
      intro x hx
      rcases lt_or_ge (p (F^[i] x)) (p x) with t|t
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,t⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,t⟩)
    rw [Nat.succ_mul]
    exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add ih b))

def wheel (D c : ℕ) (x : ZMod N) := (D : ZMod N)*x+c

omit [NeZero N] in
theorem spin (D c t : ℕ) (x : ZMod N) :
    (wheel D c)^[t] x = (D:ZMod N)^t * x + ↑(c*wind D t) := by
  induction t generalizing x with
  | zero => simp [wind]
  | succ t ih =>
    rw [Function.iterate_succ_apply,ih,wheel,pow_succ]
    unfold wind
    rw [sum_range_succ,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_pow]
    ring

omit [NeZero N] in
theorem plain (d : ZMod N) (t : ℕ) (x : ZMod N) :
    (d * ·)^[t] x = d^t*x := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply',pow_succ',mul_assoc,ih]

theorem twirl {D c : ℕ} (h : Function.Bijective (wheel (N := N) D c))
    (t : ℕ) (r : ZMod N) (i : ℕ) :
    ‖fourier (cut p t) r - stdAddChar ((↑(c*wind D i) : ZMod N)*r) *
       fourier (cut p t) ((D:ZMod N)^i*r)‖ ≤
      2 * (i:ℝ) * (debt p (wheel D c)).card / N := by
  let G := (wheel (N := N) D c)^[i]
  have e : fourier (cut p t) r =
      𝔼 x, (cut p t (G x) : ℂ)*stdAddChar (G x*r) := by
    symm
    exact Fintype.expect_bijective _ (h.iterate i) _ (fun x => (cut p t x : ℂ)*stdAddChar (x*r))
      (fun x => rfl)
  have f : stdAddChar ((↑(c*wind D i) : ZMod N)*r) *
        fourier (cut p t) ((D:ZMod N)^i*r) =
      𝔼 x, (cut p t x : ℂ)*stdAddChar (G x*r) := by
    simp only [G,spin,add_mul,map_add_eq_mul,fourier,coeff,id,mul_expect]
    apply expect_congr rfl
    intro x _
    rw [mul_assoc ((D:ZMod N)^i),mul_left_comm ((D:ZMod N)^i) x r]
    rw [mul_comm (stdAddChar _),mul_assoc]
  rw [e,f]
  simp only [← expect_sub_distrib,← sub_mul,← Complex.ofReal_sub]
  rw [Fintype.expect_eq_sum_div_card,ZMod.card,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,stdAddChar_apply,
    Circle.norm_coe,mul_one,abs_sub_comm (cut p t (G _))]
  apply (total_change p (h.iterate i) t).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast power_charge p h i) (by norm_num)

end
end Erdos195.Spiral

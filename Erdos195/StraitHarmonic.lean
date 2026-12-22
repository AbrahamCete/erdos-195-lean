import Erdos195.StraitWeight

/-! # Control the small squarefree products by the ordinary harmonic sum -/

namespace Erdos195.Strait
open Finset

variable {P A B : Finset ℕ} {j U : ℕ}

theorem harmonic (j : ℕ) :
    ∑ i ∈ Icc 1 (2^j:ℕ), (i:ℝ)⁻¹ ≤ (j:ℝ)+1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    let n := (2:ℕ)^j
    have hn : 0 < n := by unfold n;positivity
    have e : Icc 1 (2^(j+1):ℕ) = Icc 1 n ∪ Ioc n (n*2) := by
      rw [pow_succ]
      ext i
      simp only [mem_union,mem_Icc,mem_Ioc,n]
      omega
    have d : Disjoint (Icc 1 n) (Ioc n (n*2)) := by
      rw [disjoint_left]
      exact fun _ h h' => not_lt_of_ge (mem_Icc.mp h).2 (mem_Ioc.mp h').1
    have h : ∑ i ∈ Ioc n (n*2), (i:ℝ)⁻¹ ≤ 1 := by
      calc
        _ ≤ ∑ _ ∈ Ioc n (n*2), (n:ℝ)⁻¹ := by
          refine sum_le_sum fun i hi => ?_
          exact one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast (mem_Ioc.mp hi).1.le) |>.trans_eq (one_div _)
              |>.trans' (one_div _).ge
        _ = 1 := by
          rw [sum_const,Nat.card_Ioc,show n*2-n=n by omega,nsmul_eq_mul]
          exact mul_inv_cancel₀ (by positivity)
    rw [e,sum_union d]
    exact (add_le_add ih h).trans (by push_cast;linarith)

private theorem subset (h : Table P U) (t : A ⊆ P) (u : B ⊆ P)
    (e : (∏ i ∈ A, i) = ∏ i ∈ B, i) : A ⊆ B := by
  intro p hp
  have v := Nat.prime_iff.mp (h p (t hp)).1
  have g : p ∣ ∏ i ∈ B, i := by rw [←e];exact dvd_prod_of_mem id hp
  obtain ⟨q,hq,w⟩ := (v.dvd_finsetProd_iff id).mp g
  have := (Nat.prime_dvd_prime_iff_eq (h p (t hp)).1 (h q (u hq)).1).mp w
  exact this.symm ▸ hq

theorem Table.thin (h : Table P U) (q : Finset (Finset ℕ))
    (hq : ∀ A ∈ q, A ⊆ P ∧ (∏ i ∈ A, i) ≤ 2^j) :
    ∑ A ∈ q, atom A ≤ (j:ℝ)+1 := by
  let f (A : Finset ℕ) := ∏ i ∈ A, i
  have hi : Set.InjOn f (↑q) := by
    intro A ha B hb e
    exact Subset.antisymm (subset h (hq A ha).1 (hq B hb).1 e)
      (subset h (hq B hb).1 (hq A ha).1 e.symm)
  have he : q.image f ⊆ Icc 1 (2^j:ℕ) := by
    intro a ha
    obtain ⟨A,t,rfl⟩ := mem_image.mp ha
    exact mem_Icc.mpr ⟨h.prod_pos (hq A t).1,(hq A t).2⟩
  have hn := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => (i:ℝ)⁻¹)
    he (by intros;positivity)
  rw [sum_image hi] at hn
  exact hn.trans (harmonic j)

end Erdos195.Strait

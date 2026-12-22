import Erdos195.SurfChorus

/-! # The unweighted column sum diverges -/

namespace Erdos195.Surf
open Erdos195.Span Shoal Filter Finset

noncomputable def flux (P : Pattern) (j : ℕ) := ((sites P j).card:ℝ)/2^j

def Strong (F : ℕ → ℕ → Pattern) := ∀ L N, ¬ Summable (flux (F L N))

variable {C r d : ℤ} {L N J M : ℕ} {P : Pattern} {F : ℕ → ℕ → Pattern} {p : Ranking}

theorem trace_bound (P : Pattern) (J n : ℕ) :
    (trace P J).share n ≤ ∑ j ∈ Ico J (n+1), flux P j := by
  classical
  let A (j : ℕ) (x : ℤ) := ∃ y, P j y ∧ 2^j ∣ y-x
  have hh (j : ℕ) : Period (A j) j := by
    rintro x x' h ⟨y,hy,hd⟩
    exact ⟨y,hy,by rw [show y-x'=y-x+(x-x') by ring];exact dvd_add hd h⟩
  apply le_trans (b := frac n (fun x => ∃ j ∈ Ico J (n+1), A j x))
  · apply frac_mono
    rintro x _ ⟨j,hj,hk,hw⟩
    exact ⟨j,mem_Ico.mpr ⟨hj,by omega⟩,hw⟩
  refine (frac_ex n (Ico J (n+1)) A).trans (sum_le_sum ?_)
  intro j hj
  rw [Period.repeat (hh j) (show j ≤ n by have := mem_Ico.mp hj;omega),frac_card]
  exact le_rfl

/-- A uniform positive tail mass forces the unweighted column sum to
diverge. The constant need not come from a particular alphabet. -/
theorem persistent {R : ℝ} (hr : 0 ≤ R) (w : ∀ J, 1 ≤ R*(trace P J).size) :
    ¬ Summable (flux P) := by
  intro hu
  obtain ⟨s,hs⟩ := summable_iff_vanishing.mp (hu.mul_left R)
    (Set.Iio (1/2)) (Iio_mem_nhds (by norm_num))
  let J := s.sup id+1
  have ht (n : ℕ) : R*(trace (P) J).share n ≤ 1/2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (trace_bound _ _ _) (hr)) ?_
    rw [mul_sum]
    exact le_of_lt (hs _ (disjoint_left.mpr fun i hi hi' =>
      (show s.sup id < i from (mem_Ico.mp hi).1).not_ge (le_sup (f := id) hi')))
  have he := le_of_tendsto' (((trace (P) J).tend).const_mul R) ht
  exact (by norm_num : ¬ (1:ℝ) ≤ 1/2) ((w J).trans he)

theorem carries.strong (w : carries C F) : Strong F :=
  fun L N => persistent (by positivity) (w L N)

theorem Strong.thick (w : Strong F) (L N : ℕ) : Thick (fun _ => 1) (F L N) := by
  simp only [Thick,Dues,Surge.Cheap,one_mul]
  exact w L N

theorem Strong.exceeds (w : Strong F) (L N J : ℕ) {u : ℕ → ℝ} (hu : Summable u) :
    ∃ j ≥ J, u j < flux (F L N) j := by
  by_contra! h
  apply w L N
  apply (summable_nat_add_iff J).mp
  exact ((summable_nat_add_iff J).mpr hu).of_nonneg_of_le
    (fun _ => by unfold flux;positivity) (fun _ => h _ (by omega))

theorem Full.strong (w : Full p C) (r d : ℤ) (hd : 0 < d) :
    ∃ z ∈ keys C, Strong (Swell.swath p r d z) := by
  obtain ⟨z,hz,ht⟩ := w.factor r d hd
  exact ⟨z,hz,ht.strong⟩

end Erdos195.Surf

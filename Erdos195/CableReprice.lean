import Erdos195.CablePassage

/-! # Changing the charging coordinate along a sparse family -/

namespace Erdos195.Cable
open Finset

variable {P R : ℕ → Prop} {d z : ℕ}

theorem Thin.initial (N : ℕ) : Thin (fun n => n < N) := by
  apply thin_iff.mpr
  apply summable_of_ne_finset_zero (s := range N)
  intro n h
  simp [fee,show ¬ n < N by simpa using h]

theorem Heavy.late (p : Heavy P) (N : ℕ) : Heavy (fun n => N ≤ n ∧ P n) := by
  intro h
  apply p
  apply ((Thin.initial N).either h).mono
  intro n v
  by_cases q : n < N
  · exact Or.inl q
  exact Or.inr ⟨le_of_not_gt q,v⟩

theorem Heavy.mono (h : Heavy P) (v : ∀ i, P i → R i) : Heavy R :=
  fun s => h (s.mono v)

theorem Heavy.push (p : Heavy P) (G : ℕ → ℕ → Prop)
    (single : ∀ i j t, G i t → G j t → i=j)
    (C : ℕ) (g : ∀ i, P i → ∃ t : ℕ, G i t ∧ 0 < t ∧ t ≤ C*i ∧ R t) :
    Heavy R := by
  classical
  rintro ⟨f,s,h,b⟩
  apply p
  apply thin_iff.mpr
  have gp (i : ℕ) : ∃ t : ℕ, P i → G i t ∧ 0 < t ∧ t ≤ C*i ∧ R t := by
    by_cases q : P i
    · obtain ⟨t,a⟩ := g i q
      exact ⟨t,fun _ => a⟩
    exact ⟨0,fun j => False.elim (q j)⟩
  choose v e using gp
  refine summable_of_sum_le (c := (C:ℝ)*(∑' t, f t))
    (fun n => by unfold fee;split <;> positivity) ?_
  intro u
  let w := u.filter P
  have inj : Set.InjOn v ↑w := by
    intro i hi j hj q
    exact single i j _ (q ▸ (e i (mem_filter.mp hi).2).1) (e j (mem_filter.mp hj).2).1
  calc
    _ = ∑ n ∈ w, (1:ℝ)/n := by simp [w,sum_filter,fee]
    _ ≤ ∑ n ∈ w, (C:ℝ)*f (v n) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨_,q,r,z⟩ := e i (mem_filter.mp hi).2
      have ip : 0 < i := Nat.pos_of_mul_pos_left (q.trans_le r)
      rw [div_le_iff₀ (by positivity),mul_right_comm]
      exact (b _ q z).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast r) (h _))
    _ = (C:ℝ)*(∑ t ∈ w.image v, f t) := by rw [sum_image inj,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (s.sum_le_tsum _ (fun i _ => h i)) (by positivity)

end Erdos195.Cable

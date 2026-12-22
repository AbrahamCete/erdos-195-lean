import Erdos195.YardGrid

/-! # Finite-price exceptional sets for exact affine comparisons -/

namespace Erdos195.Cable
open Finset

/-- Domination by a summable price. Equivalent to convergence of the
harmonic subseries; the value at zero is irrelevant. -/
def Thin (P : ℕ → Prop) :=
  ∃ f : ℕ → ℝ, Summable f ∧ (∀ n, 0 ≤ f n) ∧
    ∀ n : ℕ, 0 < n → P n → 1 ≤ n*f n

def Heavy (P : ℕ → Prop) := ¬Thin P

noncomputable def fee (P : ℕ → Prop) (n : ℕ) : ℝ := by
  classical
  exact if P n then 1/(n:ℝ) else 0

variable {P R : ℕ → Prop} {d z : ℕ}

theorem thin_iff : Thin P ↔ Summable (fee P) := by
  classical
  constructor
  · rintro ⟨f,s,h,b⟩
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) s
    · unfold fee;split <;> positivity
    unfold fee
    split
    next v =>
      by_cases j : n = 0
      · simpa [j] using h 0
      exact (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm];exact b n (by omega) v)
    exact h _
  intro g
  refine ⟨_,g,fun n => ?_,fun n p v => ?_⟩
  · unfold fee;split <;> positivity
  simp only [fee,v,↓reduceIte]
  exact le_of_eq (by field_simp)

theorem heavy_iff : Heavy P ↔ ¬Summable (fee P) := not_congr thin_iff

theorem Thin.mono (h : Thin P) (s : ∀ n, R n → P n) : Thin R := by
  obtain ⟨f,a,b,c⟩ := h
  exact ⟨f,a,b,fun n p v => c n p (s n v)⟩

theorem Thin.either (h : Thin P) (g : Thin R) : Thin (fun n => P n ∨ R n) := by
  obtain ⟨f,a,b,c⟩ := h
  obtain ⟨m,i,j,k⟩ := g
  refine ⟨_,a.add i,fun n => add_nonneg (b n) (j n),fun n p v => ?_⟩
  simp only [mul_add]
  rcases v with v | v
  · exact (c n p v).trans (le_add_of_nonneg_right (by have := j n;positivity))
  exact (k n p v).trans (le_add_of_nonneg_left (by have := b n;positivity))

theorem Thin.pull (h : Thin P) (hd : 0 < d) (z : ℕ) :
    Thin (fun n => P (z+d*n)) := by
  obtain ⟨f,a,b,c⟩ := h
  have g : Function.Injective (fun n => z+d*n) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel e)
  refine ⟨_,(a.comp_injective g).mul_left (↑(z+d):ℝ),?_,?_⟩
  · intro n
    exact mul_nonneg (by positivity) (b _)
  intro n p v
  have l : z+d*n ≤ n*(z+d) := by
    rw [mul_add,mul_comm n d]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right z p |>.trans_eq (mul_comm z n)) le_rfl
  refine (c _ (by positivity) v).trans ?_
  simp only [Function.comp_apply,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast l) (b _)


theorem Thin.union {ι : Type} (s : Finset ι) (V : ι → ℕ → Prop)
    (v : ∀ i ∈ s, Thin (V i)) : Thin (fun n => ∃ i ∈ s, V i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,summable_zero,fun _ => le_rfl,fun _ _ h => by simp at h⟩
  | @insert a s _ ih =>
    have u := (v a (by simp)).either (ih (fun i h => v i (by simp [h])))
    exact u.mono (by simp)

theorem Thin.end_price (h : Thin P) (K : ℝ) :
    ∃ b : ℕ, ∀ s : Finset ℕ, (∀ i ∈ s, b ≤ i) →
      K*(∑ i ∈ s, fee P i) < 1 := by
  obtain ⟨t,ht⟩ := summable_iff_vanishing.mp ((thin_iff.mp h).mul_left K)
    (Set.Iio 1) (Iio_mem_nhds (by norm_num))
  refine ⟨t.sup id+1,fun s hs => ?_⟩
  rw [mul_sum]
  apply ht
  exact disjoint_left.mpr fun i hi hi' =>
    (show t.sup id < i from hs i hi).not_ge (le_sup (f := id) hi')

end Erdos195.Cable

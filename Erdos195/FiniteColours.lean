import Erdos195.Prefix
import Mathlib.Combinatorics.HalesJewett

/-! # A uniform finite interval for monochromatic progressions -/

open Finset Combinatorics

namespace Erdos195.Barrage

/-- A bounded-step version of van der Waerden, retaining the size of
the finite word space in the Hales-Jewett proof. -/
theorem colour_interval (k : ℕ) (κ : Type) [Finite κ] :
    ∃ W : ℕ, ∀ C : ℕ → κ, ∃ a d : ℕ, ∃ c : κ, 0 < d ∧ d ≤ W ∧
      ∀ i : ℕ, i < k → a+d*i < W ∧ C (a+d*i) = c := by
  classical
  obtain ⟨ι, _, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) κ
  let S (w : ι → Fin k) := ∑ i, (w i).val
  refine ⟨univ.sup S + Fintype.card ι + 1,?_⟩
  intro C
  obtain ⟨l,c,hl⟩ := hι (fun w => C (∑ i, (w i).val))
  let s : Finset ι := {i | l.idxFun i = none}
  let a := ∑ i ∈ sᶜ, ((l.idxFun i).map Fin.val).getD 0
  have hd : 0 < #s := Finset.card_pos.mpr
    ⟨l.proper.choose,Finset.mem_filter.mpr ⟨Finset.mem_univ _,l.proper.choose_spec⟩⟩
  have hb : #s ≤ Fintype.card ι := card_le_univ s
  refine ⟨a,#s,c,hd,by omega,?_⟩
  intro x hx
  let v : Fin k := ⟨x,hx⟩
  have he : a + #s*x = ∑ i, (l v i).val := by
    rw [← sum_add_sum_compl s,add_comm]
    congr 1
    · rw [← Nat.nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro i hi
      rw [l.apply_none _ _ (mem_filter.mp hi).2]
    · apply sum_congr rfl
      intro i hi
      have hh : l.idxFun i ≠ none := fun h =>
        mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,h⟩)
      obtain ⟨y,hy⟩ := Option.ne_none_iff_exists.mp hh
      simp [← hy]
  rw [he]
  refine ⟨?_,hl v⟩
  have hc : (∑ i, (l v i).val) ≤ univ.sup S := le_sup (f := S) (mem_univ (l v))
  omega

end Erdos195.Barrage

import Erdos195.KeelLanes
import Erdos195.FiniteColours

/-! # A uniformly bounded square of offsets and dilations -/

namespace Erdos195.Keel

open Finset

variable {ι α : Type} [Fintype ι]

open scoped Classical

private noncomputable def fixed (l : Combinatorics.Line α ι) (f : α → ℕ) :=
  ∑ i ∈ ({i | l.idxFun i = none} : Finset ι)ᶜ, ((l.idxFun i).map f).getD 0

private noncomputable def moving (l : Combinatorics.Line α ι) := #({i | l.idxFun i = none} : Finset ι)

private theorem add_line (l : Combinatorics.Line α ι) (f : α → ℕ) (v : α) :
    fixed l f + moving l*f v = ∑ i, f (l v i) := by
  let s : Finset ι := {i | l.idxFun i = none}
  rw [← sum_add_sum_compl s,add_comm]
  congr 1
  · unfold moving
    rw [← Nat.nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro i hi
    rw [l.apply_none _ _ (mem_filter.mp hi).2]
  · apply sum_congr rfl
    intro i hi
    have hh : l.idxFun i ≠ none := fun h =>
      mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨y,hy⟩ := Option.ne_none_iff_exists.mp hh
    simp [← hy]

/-- Same spacing in the two coordinates. -/
theorem square (k : ℕ) (κ : Type) [Finite κ] :
    ∃ W : ℕ, 0 < W ∧ ∀ C : ℕ → ℕ → κ, ∃ a b d : ℕ, ∃ c : κ, 0 < d ∧ d ≤ W ∧
      ∀ i j : ℕ, i < k → j < k →
        a+d*i < W ∧ b+d*j < W ∧ C (a+d*i) (b+d*j) = c := by
  classical
  let L := Fin k × Fin k
  let f := fun x : L => x.1.val
  let g := fun x : L => x.2.val
  obtain ⟨ι, _, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension L κ
  let S (w : ι → L) := ∑ i, f (w i)
  let T (w : ι → L) := ∑ i, g (w i)
  refine ⟨univ.sup S + univ.sup T + Fintype.card ι + 1,by omega,?_⟩
  intro C
  obtain ⟨l,c,hl⟩ := hι (fun w => C (S w) (T w))
  have hd : 0 < moving l := Finset.card_pos.mpr
    ⟨l.proper.choose,mem_filter.mpr ⟨mem_univ _,l.proper.choose_spec⟩⟩
  have hb : moving l ≤ Fintype.card ι := card_le_univ _
  refine ⟨fixed l f,fixed l g,moving l,c,hd,by omega,?_⟩
  intro i j hi hj
  let v : L := (⟨i,hi⟩,⟨j,hj⟩)
  rw [show fixed l f + moving l*i = S (l v) from add_line l f v,
    show fixed l g + moving l*j = T (l v) from add_line l g v]
  have hs : S (l v) ≤ univ.sup S := le_sup (f := S) (mem_univ _)
  have ht : T (l v) ≤ univ.sup T := le_sup (f := T) (mem_univ _)
  exact ⟨by omega,by omega,hl v⟩

end Erdos195.Keel

import Erdos195.RunTrace
import Erdos195.Radial
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Few prefixes consist of boundedly many progressions of a fixed step

The sampling set S can be entirely arbitrary. In particular S need not
be an interval or a union of any controlled number of progressions.
-/

open Finset

namespace Erdos195.Runs

theorem union_price {α ι : Type} [DecidableEq α] {S : Finset α} {I : Finset ι}
    (A : ι → Finset α) {D B : ℕ} (cover : ∀ x ∈ S, ∃ i ∈ I, x ∈ A i)
    (bound : ∀ i ∈ I, D*#(A i) ≤ B) :
    D*#S ≤ #I*B := by
  have sub : S ⊆ I.biUnion A := fun _ hx => mem_biUnion.mpr (cover _ hx)
  calc
    _ ≤ D*(∑ i ∈ I, #(A i)) := Nat.mul_le_mul_left _
      ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ i ∈ I, D*#(A i) := mul_sum _ _ _
    _ ≤ ∑ _ ∈ I, B := sum_le_sum bound
    _ = _ := by simp

variable {p : Ranking} {S U M : Finset ℤ} {d e : ℤ} {K D : ℕ}

/-- Marks measured in lattice coordinates backwards from the last point
of a final run. All intermediate sample points have to exist. -/
noncomputable def coords (U M : Finset ℤ) (e d : ℤ) : Finset ℤ := by
  classical
  exact (Ico (1-(#U:ℤ)) 1).filter (fun z =>
    e+d*z ∈ M ∧ ∀ i : ℤ, z ≤ i → i ≤ 0 → e+d*i ∈ U)

theorem mem_coords {z : ℤ} :
    z ∈ coords U M e d ↔ (1-(#U:ℤ) ≤ z ∧ z < 1) ∧ e+d*z ∈ M ∧
      ∀ i : ℤ, z ≤ i → i ≤ 0 → e+d*i ∈ U := by
  classical
  simp only [coords,mem_filter,mem_Ico]

private theorem coordinate_mark (hd : d ≠ 0)
    (hm : ∀ w ∈ M, #(rim (past p U w) d) ≤ K) (e : ℤ)
    (he : (coords U M e d).Nonempty) :
    ∃ a : ℤ, 1-(#U:ℤ) ≤ a ∧
      Marked (fun z => p (e+d*z)) a 1 true (2*K+1) (coords U M e d) := by
  let a := (coords U M e d).min' he
  have ha := mem_coords.mp (min'_mem _ he)
  refine ⟨a,ha.1.1,?_⟩
  intro w hw
  obtain ⟨⟨_,hwr⟩,hM,_⟩ := mem_coords.mp hw
  refine ⟨min'_le _ _ hw,hwr,cap_of_runs (e := e) hd ?_ (hm _ hM)⟩
  intro i hi hi'
  exact mem_past.trans (and_iff_right (ha.2.2 i hi (by omega)))

theorem last_cut (M S : Finset ℤ) (p : Ranking) (sub : M ⊆ S)
    (hne : M.Nonempty) :
    ∃ v ∈ M, M ⊆ past p S v ∧ past p S v ⊆ S ∧
      ∀ w ∈ M, past p (past p S v) w = past p S w := by
  obtain ⟨v,hv,hl⟩ := exists_max_image M p hne
  refine ⟨v,hv,fun w hw => mem_past.mpr ⟨sub hw,hl w hw⟩,
    fun _ hx => (mem_past.mp hx).1,?_⟩
  intro w hw
  ext x
  simp only [mem_past]
  have := hl w hw
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩

private theorem fixed_cost {C : ℕ} (hp : Function.Injective p) (h4 : FourFree p)
    (hd : d ≠ 0) (sub : M ⊆ S) (hm : ∀ w ∈ M, #(rim (past p S w) d) ≤ K)
    (hB : ∀ {q : Ranking} {V : Finset ℤ} {a : ℤ}, Function.Injective q → FourFree q →
      Marked q a 1 true (2*K+1) V → 1-(#S:ℤ) ≤ a → D*#V ≤ C) :
    D*#M ≤ K*C := by
  rcases M.eq_empty_or_nonempty with h0 | he
  · simp [h0]
  obtain ⟨v,hv,hM,hU,hs⟩ := last_cut M S p sub he
  let U := past p S v
  let A (e : ℤ) := (coords U M e d).image (fun z => e+d*z)
  refine le_trans (union_price (I := rim U d) A ?cover ?bound)
    (Nat.mul_le_mul_right C (hm v hv))
  case cover =>
    intro x hx
    obtain ⟨e,he,t,ht,hx',hi⟩ := reaches hd (hM hx)
    change t < #U at ht
    refine ⟨e,he,mem_image.mpr ⟨-(t:ℤ),mem_coords.mpr ⟨by omega,?_,hi⟩,?_⟩⟩
    · rw [mul_neg,← sub_eq_add_neg,← hx']
      exact hx
    · rw [mul_neg,← sub_eq_add_neg]
      exact hx'.symm
  case bound =>
    intro e _
    have hs' (w : ℤ) (hw : w ∈ M) : #(rim (past p U w) d) ≤ K := by
      unfold U
      rw [hs w hw]
      exact hm _ hw
    rcases (coords U M e d).eq_empty_or_nonempty with hc | hc
    · simp [A,hc]
    obtain ⟨a,ha,hmarks⟩ := coordinate_mark hd hs' e hc
    have hg := hB (affine_inj hp e hd) (affine_fourFree h4 e d) hmarks
    have hi : #(A e) ≤ #(coords U M e d) := card_image_le
    have : #U ≤ #S := card_le_card hU
    exact (Nat.mul_le_mul_left D hi).trans (hg (by omega))

/-- Uniform in the nonzero lattice step, including its sign. -/
theorem fixed_rate (K D : ℕ) : ∃ B : ℕ, ∀ {p : Ranking} {S M : Finset ℤ} {d : ℤ},
    Function.Injective p → FourFree p → d ≠ 0 → M ⊆ S →
    (∀ w ∈ M, #(rim (past p S w) d) ≤ K) → D*#M ≤ K*(#S+B) := by
  obtain ⟨B,hB⟩ := interval_rate (2*K+1) D
  refine ⟨B,?_⟩
  intro p S M d hp h4 hd sub hm
  refine fixed_cost hp h4 hd sub hm ?_
  intro q V a hq hf hv ha
  exact (hB hq hf hv).trans (by omega)

theorem fixed {j : ℕ} (hp : Function.Injective p) (h4 : FourFree p)
    (hd : d ≠ 0) (sub : M ⊆ S) (hm : ∀ w ∈ M, #(rim (past p S w) d) ≤ K)
    (cap : #S ≤ 3^j) : #M ≤ K*toll j (2*K+1) := by
  rw [← one_mul (#M)]
  refine fixed_cost hp h4 hd sub hm ?_
  intro q V a hq hf hv ha
  rw [one_mul]
  exact growth hq hf j _ (by omega) hv

end Erdos195.Runs

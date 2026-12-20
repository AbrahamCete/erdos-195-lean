import Erdos195.FibreBit
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A variable-length rank on a prescribed set of dyadic levels

Only comparisons splitting at a level in D will cost height. Reading
the first t bits, but retaining only those in D, gives an integer label
and a dyadic interval of length fee D t. Its right endpoint never
increases under refinement. Moving to a strictly earlier word frees at
least the length of one interval at that precision.
-/

namespace Erdos195.Sieve

open scoped Classical
open Ray Finset

noncomputable def mask (D : Set ℕ) (K : ℕ) := (Finset.range K).filter (· ∈ D)

theorem mem_mask {D : Set ℕ} {K k : ℕ} : k ∈ mask D K ↔ k < K ∧ k ∈ D := by
  simp [mask]

theorem mask_mono (D : Set ℕ) {K J : ℕ} (h : K ≤ J) : mask D K ⊆ mask D J :=
  fun _ hk => mem_mask.mpr ⟨(mem_mask.mp hk).1.trans_le h,(mem_mask.mp hk).2⟩

noncomputable def fee (D : Set ℕ) (t : ℕ) : ℝ := 1 / 2^(mask D t).card

def Diverges (D : Set ℕ) : Prop := ¬Summable (fee D)

noncomputable def paid (D : Set ℕ) (t : ℕ) : ℝ :=
  ∑ j ∈ range t, fee D (j+1)

noncomputable def label (D : Set ℕ) (e : Preference) (x : ℤ) : ℕ → ℕ
  | 0 => 0
  | t+1 => if t ∈ D then 2*label D e x t + (if key e x t then 1 else 0)
    else label D e x t

noncomputable def upper (D : Set ℕ) (e : Preference) (x : ℤ) (t : ℕ) : ℝ :=
  (label D e x t + 1 : ℝ) / 2^(mask D t).card

variable {D : Set ℕ} {e : Preference} {x y : ℤ} {k t : ℕ}

theorem mask_step (D : Set ℕ) (t : ℕ) :
    (mask D (t+1)).card = if t ∈ D then (mask D t).card+1 else (mask D t).card := by
  have hn : t ∉ mask D t := fun h => (Nat.lt_irrefl _) (mem_mask.mp h).1
  unfold mask
  rw [range_add_one,filter_insert]
  split
  · exact card_insert_of_notMem hn
  · rfl

theorem label_lt (D : Set ℕ) (e : Preference) (x : ℤ) (t : ℕ) :
    label D e x t < 2^(mask D t).card := by
  induction t with
  | zero => simp [label,mask]
  | succ t ih =>
    rw [label,mask_step]
    split
    · rw [pow_succ]
      split <;> omega
    · exact ih

theorem label_eq (h : ∀ i < t, key e x i = key e y i) : label D e x t = label D e y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [label,label,h t (by omega),ih (fun _ hi => h _ (by omega))]

theorem label_strict (s : Split k x y) (hk : k ∈ D) (ho : code e x < code e y)
    (ht : k < t) : label D e x t < label D e y t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hh | rfl
    · have h := ih hh
      rw [label,label]
      split_ifs <;> omega
    · have he : label D e x k = label D e y k := by
        apply label_eq
        intro j hj
        obtain ⟨r,a,b,_,_,_,rfl,rfl⟩ := s
        exact (key_below e hj r a).trans (key_below e hj r b).symm
      have hy : key e y k = true := by
        obtain ⟨r,a,b,_,_,hp,rfl,rfl⟩ := s
        rw [code_split _ _ _ hp] at ho
        simp [key_at,← ho,hp.symm]
      simp [label,hk,he,s.bit_fast ho,hy]

theorem upper_le (D : Set ℕ) (e : Preference) (x : ℤ) (t : ℕ) : upper D e x t ≤ 1 := by
  unfold upper
  rw [div_le_one (by positivity)]
  exact_mod_cast label_lt D e x t

theorem upper_next (D : Set ℕ) (e : Preference) (x : ℤ) (t : ℕ) :
    upper D e x (t+1) ≤ upper D e x t := by
  unfold upper
  rw [label,mask_step]
  split
  · rw [pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
    split <;> push_cast <;> nlinarith [show 0 < (2:ℝ)^(mask D t).card by positivity]
  · exact le_rfl

theorem fee_pos (D : Set ℕ) (t : ℕ) : 0 < fee D t := by unfold fee; positivity

theorem fee_anti (D : Set ℕ) : Antitone (fee D) := by
  intro i j h
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (card_le_card (mask_mono D h)))

theorem paid_mono (D : Set ℕ) : Monotone (paid D) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => (fee_pos _ _).le)

theorem cheaper (s : Split k y x) (hk : k ∈ D) (ho : code e y < code e x)
    (ht : k < t+1) :
    paid D (t+1) + upper D e y (t+1) ≤ paid D t + upper D e x t := by
  have hh : fee D (t+1) + upper D e y (t+1) ≤ upper D e x (t+1) := by
    unfold upper fee
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h : (label D e y (t+1) : ℝ) + 1 ≤ label D e x (t+1) := by
      exact_mod_cast label_strict s hk ho ht
    linarith
  unfold paid
  rw [sum_range_succ,add_assoc]
  exact add_le_add_right (hh.trans (upper_next _ _ _ _)) _

theorem Diverges.spill (hd : Diverges D) (v : ℝ) : ∃ t, v < paid D t := by
  by_contra! h
  exact hd ((summable_nat_add_iff (f := fee D) 1).mp
    (summable_of_sum_range_le (fun _ => (fee_pos _ _).le) h))

theorem Diverges.prefix (hd : Diverges D) (L : ℕ) : Diverges (Set.Iio L ∪ D) := by
  let E := Set.Iio L ∪ D
  intro hs
  have hh (t : ℕ) : (mask E t).card ≤ L+(mask D t).card := by
    have hu : mask E t ⊆ range L ∪ mask D t := by
      intro k hk
      obtain ⟨ht,hk' | hk'⟩ := mem_mask.mp hk
      · exact mem_union.mpr (.inl (mem_range.mpr hk'))
      · exact mem_union.mpr (.inr (mem_mask.mpr ⟨ht,hk'⟩))
    exact (card_le_card hu).trans (by simpa using card_union_le (range L) (mask D t))
  apply hd
  refine (hs.mul_left ((2:ℝ)^L)).of_nonneg_of_le (fun _ => (fee_pos _ _).le) ?_
  intro t
  change fee D t ≤ 2^L * fee E t
  unfold fee
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (hh t)

end Erdos195.Sieve

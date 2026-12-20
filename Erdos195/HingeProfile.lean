import Erdos195.HingeIntervals

/-!
# Window law for the optimal moving-interval approximation

The discrepancy of the first m values is the fewest omissions from an
interval of m consecutive integers. The position is optimized afresh at
every time. Every short time window has a common centre witnessing a
V-shaped lower envelope for *all* these discrepancies.
-/

namespace Erdos195.Hinge

def shown (f : ℕ ≃ ℤ) (m : ℕ) : Finset ℤ := (Finset.range m).image f

def missed (f : ℕ ≃ ℤ) (m : ℕ) (a : ℤ) : ℕ :=
  (Finset.Ico a (a+m) \ shown f m).card

theorem has_error (f : ℕ ≃ ℤ) (m : ℕ) : ∃ k : ℕ, ∃ a : ℤ, k = missed f m a :=
  ⟨_, 0, rfl⟩

noncomputable def error (f : ℕ ≃ ℤ) (m : ℕ) : ℕ := by
  classical
  exact Nat.find (has_error f m)

variable {f : ℕ ≃ ℤ} {m n X W : ℕ}

theorem optimal (f : ℕ ≃ ℤ) (m : ℕ) : ∃ a, error f m = missed f m a := by
  classical
  exact Nat.find_spec (has_error f m)

theorem error_le (f : ℕ ≃ ℤ) (m : ℕ) (a : ℤ) : error f m ≤ missed f m a := by
  classical
  exact Nat.find_min' (has_error f m) ⟨a,rfl⟩

theorem mem_shown (f : ℕ ≃ ℤ) (m : ℕ) (x : ℤ) :
    x ∈ shown f m ↔ f.symm x < m := by
  rw [shown, Finset.mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    simpa using hi
  · exact fun h => ⟨_, Finset.mem_range.mpr h, f.apply_symm_apply x⟩

theorem mismatch (f : ℕ ≃ ℤ) (m : ℕ) :
    ∃ (a : ℤ) (S : Finset ℤ), Approx f.symm m a (a+m) S ∧ S.card ≤ 2*error f m := by
  obtain ⟨a,ha⟩ := optimal f m
  let I := Finset.Ico a (a+m)
  let J := shown f m
  have hI : I.card = m := by simp [I]
  have hJ : J.card = m := by
    rw [show J = (Finset.range m).image f from rfl, Finset.card_image_of_injective _ f.injective]
    exact Finset.card_range m
  have h₁ := Finset.card_sdiff_add_card_inter I J
  have h₂ := Finset.card_sdiff_add_card_inter J I
  rw [Finset.inter_comm] at h₂
  change error f m = (I \ J).card at ha
  refine ⟨a, (I \ J) ∪ (J \ I), ?_, ?_⟩
  · intro x hx
    rw [← mem_shown, ← Finset.mem_Ico]
    constructor
    · exact fun h => by_contra fun hn =>
        hx (Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨h,hn⟩)))
    · exact fun h => by_contra fun hn =>
        hx (Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨h,hn⟩)))
  exact (Finset.card_union_le _ _).trans (by omega)

/-- A pair of independently optimized intervals cannot track the
growing prefix too closely, even when they translate freely. -/
theorem transition (hf : ¬ HasMonotoneAP f 4) (ho : m ≤ n) (hw : 24*(n-m) ≤ m) :
    n-m ≤ 4*error f m + 4*error f n + 2 := by
  obtain ⟨a,S,hs,hS⟩ := mismatch f m
  obtain ⟨b,T,ht,hT⟩ := mismatch f n
  have hm : Approx f.symm m a (a+m) (S ∪ T) :=
    fun x hx => hs x (fun h => hx (Finset.mem_union_left _ h))
  have hn : Approx f.symm n b (b+n) (S ∪ T) :=
    fun x hx => ht x (fun h => hx (Finset.mem_union_right _ h))
  have := instability f.symm.injective ((fourFree_iff f).mpr hf) hm hn ho (by omega)
  have := Finset.card_union_le S T
  omega

/-- All the short-window inequalities have a single simultaneous
witness; there is no need to specify a time of best fit. -/
theorem window (hf : ¬ HasMonotoneAP f 4) (hw : 24*W ≤ X) :
    ∃ t : ℤ, ∀ j ∈ Finset.Icc X (X+W), |(j:ℤ)-t| ≤ 4*(error f j:ℤ)+1 := by
  let lo := fun j : ℕ => (j:ℤ)-4*error f j-1
  obtain ⟨i,hi,hu⟩ := Finset.exists_max_image (Finset.Icc X (X+W)) lo
    ⟨X, Finset.mem_Icc.mpr (by omega)⟩
  refine ⟨lo i, ?_⟩
  intro j hj
  have hl := hu j hj
  obtain ⟨_,_⟩ := Finset.mem_Icc.mp hi
  obtain ⟨_,_⟩ := Finset.mem_Icc.mp hj
  rw [abs_le]
  unfold lo at *
  by_cases h : j ≤ i
  · have := transition hf h (by omega)
    omega
  omega

theorem few (hf : ¬ HasMonotoneAP f 4) (hw : 24*W ≤ X) (k : ℕ) :
    ((Finset.Icc X (X+W)).filter (fun j => error f j ≤ k)).card ≤ 8*k+3 := by
  obtain ⟨t,ht⟩ := window hf hw
  let I := Finset.Icc (t-4*k-1) (t+4*k+1)
  have h : ((Finset.Icc X (X+W)).filter (fun j => error f j ≤ k)).card ≤ I.card := by
    apply Finset.card_le_card_of_injOn (fun j : ℕ => (j:ℤ))
    · intro j hj
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hj
      have := abs_le.mp (ht j h₁)
      exact Finset.mem_Icc.mpr (by dsimp; omega)
    · intro i _ j _ he
      simp at he
      exact he
  unfold I at h
  rw [Int.card_Icc] at h
  omega

end Erdos195.Hinge

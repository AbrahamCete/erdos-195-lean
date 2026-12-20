import Erdos195.SieveCriterion

/-!
# Variable precision on a compressed binary tree

At depth t retain the active levels below u(t). Enlarging the radius
can cost arbitrarily little; steps that do not enlarge it cost nothing.
-/

namespace Erdos195.Harbour

open Finset Sieve Ray

def Free (D : Set ℕ) (u : ℕ → ℕ) : Prop := ¬ Summable fun t => fee D (u t)

noncomputable def toll (D : Set ℕ) (u : ℕ → ℕ) (t : ℕ) : ℝ :=
  ∑ i ∈ range t, fee D (u (i+1))

variable {D : Set ℕ} {u : ℕ → ℕ} {x y : ℤ} {k t : ℕ} {e : Preference}

theorem Free.spill (hd : Free D u) (v : ℝ) : ∃ t, v < toll D u t := by
  by_contra! h
  exact hd ((summable_nat_add_iff (f := fun t => fee D (u t)) 1).mp
    (summable_of_sum_range_le (fun _ => (fee_pos _ _).le) h))

theorem toll_mono (D : Set ℕ) (u : ℕ → ℕ) : Monotone (toll D u) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => (fee_pos _ _).le)

theorem tied (s : Split k y x) (h : t ≤ k) : label D e y t = label D e x t := by
  apply label_eq
  intro i hi
  obtain ⟨r,a,b,_,_,_,rfl,rfl⟩ := s
  exact (key_below e (hi.trans_le h) r a).trans (key_below e (hi.trans_le h) r b).symm

theorem cheaper (s : Split k y x) (ho : code e y < code e x) (hk : k ∈ D)
    (ht : k < t) : fee D t + upper D e y t ≤ upper D e x t := by
  unfold upper fee
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h : (label D e y t : ℝ) + 1 ≤ label D e x t := by
    exact_mod_cast label_strict s hk ho ht
  linarith

theorem earlier (s : Split k y x) (ho : code e y < code e x) (hk : k ∈ D) (t : ℕ) :
    upper D e y t ≤ upper D e x t := by
  rcases lt_or_ge k t with h | h
  · linarith [cheaper s ho hk h,fee_pos D t]
  · unfold upper
    rw [tied s h]

theorem upper_anti (D : Set ℕ) (e : Preference) (x : ℤ) :
    Antitone (upper D e x) := antitone_nat_of_succ_le (upper_next _ _ _)

/-- Remaining strictly below every dyadic ceiling that contains x. -/
def Stable (y x : ℤ) := ∀ t : ℕ, x.natAbs < 2^t → y.natAbs < 2^t

theorem stable_of_abs (h : y.natAbs ≤ x.natAbs) : Stable y x :=
  fun _ ht => h.trans_lt ht

def Budget (D : Set ℕ) (u : ℕ → ℕ) (e : Preference) (v : ℝ) (x : ℤ) :=
  ∃ t, x.natAbs < 2^t ∧ toll D u t + upper D e x (u t) ≤ v

variable {v : ℝ}

theorem endowment (D : Set ℕ) (u : ℕ → ℕ) (e : Preference) (x : ℤ) :
    ∃ v, Budget D u e v x :=
  ⟨_,x.natAbs,Nat.lt_two_pow_self,le_rfl⟩

theorem Budget.bound (h : Budget D u e v x) {N : ℕ} (hN : v < toll D u N) :
    x.natAbs ≤ 2^N := by
  obtain ⟨t,ht,hu⟩ := h
  have hh : t < N := by
    by_contra! h'
    have h₀ : 0 < upper D e x (u t) := by unfold upper; positivity
    linarith [toll_mono D u h']
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hh.le
  omega

theorem Budget.step (h : Budget D u e v x) (hm : Monotone u) (s : Split k y x)
    (ho : code e y < code e x) (hk : k ∈ D)
    (hh : Stable y x ∨ y.natAbs ≤ 2*x.natAbs ∧ k < u (2*y.natAbs).log2) : Budget D u e v y := by
  obtain ⟨t,ht,hu⟩ := h
  rcases hh with hh | ⟨hw,hh⟩
  · exact ⟨t,hh t ht,(add_le_add_right (earlier s ho hk _) _).trans hu⟩
  have hy : y.natAbs < 2^(t+1) := by rw [pow_succ]; omega
  have hl : (2*y.natAbs).log2 ≤ t+1 := by
    rcases eq_or_ne (2*y.natAbs) 0 with he | he
    · simp [he]
    · exact Nat.le_of_lt_succ ((Nat.log2_lt he).mpr (show 2*y.natAbs < 2^(t+1+1) by
        rw [pow_succ]; omega))
  refine ⟨t+1,hy,le_trans ?_ hu⟩
  unfold toll
  rw [sum_range_succ,add_assoc]
  exact add_le_add_right ((cheaper s ho hk (hh.trans_le (hm hl))).trans
    (upper_anti _ _ _ (hm (Nat.le_succ t)))) _

end Erdos195.Harbour

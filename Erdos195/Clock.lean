import Erdos195.IslandRank

/-!
# Refining the residue classes along the old paths

Each low word gets a range of heights and a second binary word of
variable length. That refinement makes the step between points in a
cell grow at least like log X times log log X. In the last second word
each further disfavoured bit loses one height; the process stops only
once a cell containing an old point is effectively a singleton.
-/

namespace Erdos195.Thin

open Ray

variable {e : Preference} {x y : ℤ} {k K D : ℕ}

theorem index_le (e : Preference) (K : ℕ) (x : ℤ) : index e K x ≤ 2^K := by
  have h := Set.ncard_le_ncard (Set.subset_univ (Set.Iio (lowCode e K x)))
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,
    Fintype.card_congr (ofLex : Lex (Fin K → Bool) ≃ _), Fintype.card_fun] at h
  simpa [index] using h

/-- A second word of variable length J. It will index cells in the
    height range [D,19D] with D=2^J. The largest possible J is ≤ 7·2^K. -/
noncomputable def width (K : ℕ) (e : Preference) (x : ℤ) := K + 6*(2^K-index e K x)

noncomputable def budget (K : ℕ) (e : Preference) (x : ℤ) := 2^width K e x

def ceiling (K : ℕ) := 19 * 2^(7*2^K)

theorem width_bound (K : ℕ) (e : Preference) (x : ℤ) :
    K ≤ width K e x ∧ width K e x ≤ 7*2^K := by
  have := Nat.lt_two_pow_self (n := K)
  unfold width
  omega

theorem budget_bound (K : ℕ) (e : Preference) (x : ℤ) :
    K+1 ≤ budget K e x ∧ 19 * budget K e x ≤ ceiling K := by
  obtain ⟨hl,hu⟩ := width_bound K e x
  exact ⟨lt_of_le_of_lt hl Nat.lt_two_pow_self, Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) hu)⟩

theorem jump (h : index e K x < index e K y) :
    19 * budget K e y < budget K e x := by
  have hx := index_le e K y
  have hh : width K e y+6 ≤ width K e x := by unfold width; omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  rw [pow_add] at hp
  have := Nat.lt_two_pow_self (n := width K e y)
  unfold budget
  omega

private theorem stop_exists (K D : ℕ) (e : Preference) (x : ℤ) :
    ∃ j : ℕ, j = 16*D ∨ key e x (K+j) = false := ⟨16*D, .inl rfl⟩

noncomputable def skip (K D : ℕ) (e : Preference) (x : ℤ) :=
  Nat.find (stop_exists K D e x)

theorem skip_le (K D : ℕ) (e : Preference) (x : ℤ) : skip K D e x ≤ 16*D :=
  Nat.find_min' (stop_exists K D e x) (.inl rfl)

theorem skip_early (h : skip K D e x < 16*D) :
    key e x (K+skip K D e x) = false :=
  (Nat.find_spec (stop_exists K D e x)).resolve_left h.ne

theorem before_skip {j : ℕ} (hj : j < skip K D e x) : key e x (K+j) = true :=
  Bool.eq_true_of_not_eq_false (fun he => Nat.find_min (stop_exists K D e x) hj (.inr he))

theorem bits_below (s : Split k x y) (e : Preference) {j : ℕ} (hj : j < k) :
    key e x j = key e y j := by
  obtain ⟨r,a,b,_,_,_,rfl,rfl⟩ := s
  exact (key_below e hj r a).trans (key_below e hj r b).symm

theorem split_bits (s : Split k x y) (h : code e x < code e y) :
    key e x k = false ∧ key e y k = true := by
  obtain ⟨r,a,b,_,_,hd,rfl,rfl⟩ := s
  rw [code_split e k r hd] at h
  simp [key_at,← h,hd.symm]

theorem skip_mono (s : Split k x y) (hk : K ≤ k) (h : code e x < code e y) :
    skip K D e x ≤ skip K D e y := by
  by_contra! hlt
  have hs := skip_early (hlt.trans_le (skip_le _ _ _ _))
  have hs' := before_skip hlt
  have hh : K + skip K D e y ≤ k := by
    by_contra! hn
    have hu := before_skip (lt_trans (by omega : k-K < skip K D e y) hlt)
    rw [Nat.add_sub_of_le hk, (split_bits s h).1] at hu
    contradiction
  rcases hh.eq_or_lt with he | ht
  · rw [he,(split_bits s h).2] at hs
    contradiction
  · rw [bits_below s e ht, hs] at hs'
    contradiction

theorem skip_tie (s : Split k x y) (hk : K ≤ k) (ht : skip K D e x = skip K D e y) :
    K + skip K D e x ≤ k ∧ (skip K D e x < 16*D → K + skip K D e x < k) := by
  have he : key e x k ≠ key e y k := by
    rcases code_cases s.ne e with h | h
    · simp [(split_bits s h).1,(split_bits s h).2]
    · simp [(split_bits s.symm h).1,(split_bits s.symm h).2]
  have hl : K + skip K D e x ≤ k := by
    by_contra! hn
    have h₁ := before_skip (show k-K < skip K D e x by omega)
    have h₂ := before_skip (show k-K < skip K D e y by omega)
    rw [Nat.add_sub_of_le hk] at h₁ h₂
    exact he (h₁.trans h₂.symm)
  refine ⟨hl,fun hm => hl.lt_of_ne (fun hu => he ?_)⟩
  rw [← hu,skip_early hm,ht,skip_early (ht ▸ hm)]

theorem skip_copy (s : Split k x y)
    (hl : K + skip K D e x ≤ k) (he : skip K D e x < 16*D → K + skip K D e x < k) :
    skip K D e x = skip K D e y := by
  rcases lt_trichotomy (skip K D e x) (skip K D e y) with h | h | h
  · have hs := h.trans_le (skip_le _ _ _ _)
    have ht := skip_early hs
    rw [bits_below s e (he hs), before_skip h] at ht
    contradiction
  · exact h
  · have ht := skip_early (h.trans_le (skip_le _ _ _ _))
    rw [← bits_below s e (by omega), before_skip h] at ht
    contradiction

variable {J : ℕ}

def middle (K J : ℕ) (e : Preference) (x : ℤ) : Lex (Fin J → Bool) :=
  toLex fun j => key e x (K+j)

noncomputable def offset (K J : ℕ) (e : Preference) (x : ℤ) :=
  (Set.Iio (middle K J e x)).ncard

theorem offset_le (K J : ℕ) (e : Preference) (x : ℤ) : offset K J e x ≤ 2^J := by
  have h := Set.ncard_le_ncard (Set.subset_univ (Set.Iio (middle K J e x)))
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,
    Fintype.card_congr (ofLex : Lex (Fin J → Bool) ≃ _), Fintype.card_fun] at h
  simpa [offset] using h

theorem offset_lt (s : Split k x y) (hk : K ≤ k) (hu : k < K+J)
    (h : code e x < code e y) : offset K J e x < offset K J e y := by
  have hl : middle K J e x < middle K J e y := by
    change ∃ i : Fin J, (∀ j, j < i → key e x (K+j) = key e y (K+j)) ∧
      key e x (K+i) < key e y (K+i)
    refine ⟨⟨k-K,by omega⟩,fun j hj => bits_below s e (by
      change j.val < k-K at hj
      omega), ?_⟩
    change key e x (K+(k-K)) < key e y (K+(k-K))
    rw [Nat.add_sub_of_le hk, (split_bits s h).1,(split_bits s h).2]
    decide
  exact Set.ncard_lt_ncard (Set.Iio_ssubset_Iio hl)

theorem offset_eq (s : Split k x y) (hu : K+J ≤ k) (e : Preference) :
    offset K J e x = offset K J e y := by
  have hl : middle K J e x = middle K J e y := by
    apply ofLex.injective
    funext j
    exact bits_below s e (show K+j.val < k by omega)
  unfold offset
  rw [hl]

/-- Every ordinary second word receives one height. The last, least
    preferred word alone gets a long chain for isolating old values. -/
noncomputable def level (K J : ℕ) (e : Preference) (x : ℤ) :=
  if J ≤ skip K (2^J) e x then 17 * 2^J - skip K (2^J) e x
  else 18 * 2^J + 1 - offset K J e x

theorem level_range (K J : ℕ) (e : Preference) (x : ℤ) :
    2^J ≤ level K J e x ∧ level K J e x ≤ 19*2^J := by
  have := offset_le K J e x
  have := skip_le K (2^J) e x
  have := Nat.lt_two_pow_self (n := J)
  unfold level
  split <;> omega

theorem level_strict (s : Split k x y) (hk : K ≤ k) (hu : k < K+J)
    (h : code e x < code e y) : level K J e y < level K J e x := by
  have hl : skip K (2^J) e x < J := by
    by_contra! hge
    have hs := before_skip (by omega : k-K < skip K (2^J) e x)
    rw [Nat.add_sub_of_le hk,(split_bits s h).1] at hs
    contradiction
  have := offset_lt s hk hu h
  have := offset_le K J e x
  have := offset_le K J e y
  unfold level
  rw [ite_eq_right hl.not_ge]
  split <;> omega

theorem level_le (s : Split k x y) (hk : K ≤ k) (h : code e x < code e y) :
    level K J e y ≤ level K J e x := by
  rcases lt_or_ge k (K+J) with hu | hu
  · exact (level_strict s hk hu h).le
  have he := offset_eq s hu e
  have hg := skip_mono (D := 2^J) s hk h
  have := offset_le K J e x
  unfold level
  split <;> split <;> omega

theorem level_copy (s : Split k x y) (hu : K+J ≤ k)
    (he : level K J e x = level K J e y) {z : ℤ} (sz : Split k x z) :
    level K J e x = level K J e z := by
  have ho := offset_eq sz hu e
  have hs := skip_le K (2^J) e x
  have hs' := skip_le K (2^J) e y
  have := offset_le K J e y
  unfold level at he ⊢
  by_cases hx : J ≤ skip K (2^J) e x
  · rw [ite_eq_left hx] at he
    have hh : skip K (2^J) e x = skip K (2^J) e y := by split at he <;> omega
    obtain ⟨hl,ht⟩ := skip_tie s (by omega) hh
    rw [skip_copy sz hl ht,ho]
  · have hz : ¬J ≤ skip K (2^J) e z := by
      intro hh
      have hh' := skip_early (show skip K (2^J) e x < 16 * 2^J by
        have := Nat.lt_two_pow_self (n := J)
        omega)
      rw [bits_below sz e (by omega), before_skip (by omega : skip K (2^J) e x <
        skip K (2^J) e z)] at hh'
      contradiction
    rw [ite_eq_right hx,ite_eq_right hz,ho]

noncomputable def height (K : ℕ) (e : Preference) (x : ℤ) :=
  level K (width K e x) e x

theorem height_range (K : ℕ) (e : Preference) (x : ℤ) :
    budget K e x ≤ height K e x ∧ height K e x ≤ 19 * budget K e x :=
  level_range _ _ _ _

theorem height_bound (K : ℕ) (e : Preference) (x : ℤ) :
    K < height K e x ∧ height K e x ≤ ceiling K := by
  have := height_range K e x
  have := budget_bound K e x
  omega

theorem index_lower (h : index e K x < index e K y) : height K e y < height K e x :=
  lt_of_le_of_lt (height_range _ _ _).2 ((jump h).trans_le (height_range _ _ _).1)

theorem same_width (s : Split k x y) (hk : K ≤ k) (e : Preference) :
    width K e x = width K e y := by unfold width; rw [s.index_eq hk e]

theorem height_le (h : code e x < code e y) : height K e y ≤ height K e x := by
  obtain ⟨k,s⟩ := split_exists (show x ≠ y from fun he => h.ne (congrArg (code e) he))
  rcases lt_or_ge k K with hk | hk
  · exact (index_lower (s.index_lt hk h)).le
  unfold height
  rw [same_width s hk e]
  exact level_le s hk h

theorem height_split (s : Split k x y) (he : height K e x = height K e y) : K ≤ k := by
  by_contra! hk
  rcases code_cases s.ne e with h | h
  · exact he.symm.not_lt (index_lower (s.index_lt hk h))
  · exact he.not_lt (index_lower (s.symm.index_lt hk h))

theorem height_lock (s : Split k x y) (he : height K e x = height K e y) :
    K + width K e x ≤ k := by
  have hk := height_split s he
  unfold height at he
  rw [← same_width s hk e] at he
  by_contra! hu
  rcases code_cases s.ne e with h | h
  · exact he.symm.not_lt (level_strict s hk hu h)
  · exact he.not_lt (level_strict s.symm hk hu h)

theorem height_copy {z : ℤ} (s : Split k x y) (he : height K e x = height K e y)
    (sz : Split k x z) : height K e x = height K e z := by
  have hk := height_split s he
  have hu := height_lock s he
  unfold height at he ⊢
  rw [← same_width s hk e] at he
  rw [← same_width sz hk e]
  exact level_copy s hu he sz

end Erdos195.Thin

import Erdos195.CornerChecks

/-! # Lifting the 16 checks to all block lengths and every higher bit -/

namespace Erdos195.Corner.Build

variable {p q : Point} {t s : ℤ} {i j : ℕ}

theorem mem_levels : i ∈ levels ↔ i < 4 := by
  simp [levels]; omega

private theorem residue (t : ℤ) (p : Point) :
    coord p t = 2^4*(p.1*(t/16))+coord p (t%16) := by
  unfold coord
  have he := Int.emod_add_mul_ediv t 16
  have h := congrArg (p.1 * ·) he
  rw [mul_add,show p.1*(16*(t/16)) = 2^4*(p.1*(t/16)) by ring] at h
  omega

theorem low_bit (t : ℤ) (p : Point) (h : i < 4) :
    key (pref t) (coord p t) i = flag (t%16) p i := by
  rw [residue t p,key_below (pref t) h]
  simp [flag,key,pref,h]

theorem high_bit (h : Fixed (t%16) p s) (hi : 4 ≤ i) :
    key (pref t) (coord p t) i = decide (s ≠ 0) := by
  have hd : (16:ℤ) ∣ 2^i := pow_dvd_pow 2 hi
  have he : coord p t%2^i%16 = coord p (t%16)%16 := by
    rw [Int.emod_emod_of_dvd _ hd,residue t p]
    norm_num
  have hm : pole (t%16) (coord p t%2^i) = p := by
    unfold pole; rw [he]; exact h.1
  unfold key
  simp only [pref,show ¬i < 4 by omega,↓reduceIte]
  simp only [hm,decide_eq_decide]
  have := h.2
  omega

theorem first (h : Before (t%16) p q j) (hj : j ∈ levels) :
    FirstBit (pref t) (coord p t) (coord q t) j := by
  have ht := mem_levels.mp hj
  refine ⟨fun i hi => ?_,?_⟩
  · have hh := lt_trans hi ht
    rw [low_bit t p hh,low_bit t q hh]
    exact h.1 i (mem_levels.mpr hh) hi
  · rw [low_bit t p ht,low_bit t q ht]
    exact h.2

theorem wins (h : Wins (t%16) p q) :
    ¬ code (pref t) (coord q t) < code (pref t) (coord p t) := by
  rcases h with ⟨j,hj,h⟩|⟨he,h⟩
  · exact not_lt_of_ge (first h hj).lt.le
  rintro ⟨i,_,hi⟩
  change key (pref t) (coord q t) i < key (pref t) (coord p t) i at hi
  by_cases hb : i < 4
  · rw [low_bit t p hb,low_bit t q hb,he i (mem_levels.mpr hb)] at hi
    exact lt_irrefl _ hi
  · rcases h with h|h
    · rw [high_bit h (le_of_not_gt hb)] at hi
      exact not_lt_of_ge (Bool.false_le _) hi
    · rw [high_bit h (le_of_not_gt hb)] at hi
      exact not_lt_of_ge (Bool.le_true _) hi

theorem adjacent (h : Adjacent (t%16) p q) :
    Neighbours (pref t) (coord p t) (coord q t) := by
  obtain ⟨hp,hq,j,hj,hj',he⟩ := h
  apply (first hj' hj).neighbour
  intro i hi
  by_cases hb : i < 4
  · rw [low_bit t p hb,low_bit t q hb]
    exact he i (mem_levels.mpr hb) hi
  · rw [high_bit hp (le_of_not_gt hb),high_bit hq (le_of_not_gt hb)]
    decide

/-- The complete set of crossing pairs. At least one edge is either
backwards already or an adjacent pair that can be reversed. -/
theorem covered (t x k : ℤ) (hx : 0 < x) (hk : 0 ≤ k)
    (ha : 2*x+k ≤ 8-2*(t%2)) (hb : x+2*k < 8-2*(t%2)) :
    ¬ code (pref t) (-t-2*x-k) < code (pref t) (-x) ∨
    ¬ code (pref t) (t+k) < code (pref t) (2*t+2*k+x) ∨
    Neighbours (pref t) (-t-2*x-k) (-x) ∨
    Neighbours (pref t) (t+k) (2*t+2*k+x) := by
  have h := panel (t%16) x k (by omega) (by omega) hx hk (by omega) (by omega)
  have he : coord (A x k) t = -t-2*x-k := by unfold coord A; dsimp; ring
  have hf : coord (B x) t = -x := by simp [coord,B]
  have hg : coord (C k) t = t+k := by simp [coord,C]
  have hh : coord (D x k) t = 2*t+2*k+x := by unfold coord D; dsimp; ring
  rw [← he,← hf,← hg,← hh]
  rcases h with h|h|h|h
  · exact .inl (wins h)
  · exact .inr (.inl (wins h))
  · exact .inr (.inr (.inl (adjacent h)))
  · exact .inr (.inr (.inr (adjacent h)))

end Erdos195.Corner.Build

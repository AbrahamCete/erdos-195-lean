import Erdos195.Gate

/-!
# Placing each integer at its first eligible stage

At stage i the current ray is nonnegative in coordinates orient i.
Points close to that stage but still unplaced will land in one of
the next two stages, according to their sign.
-/

namespace Erdos195.Thin

open Island Ray

@[simp] theorem orient_twice (i : ℕ) (x : ℤ) : orient i (orient i x) = x := by
  by_cases h : i%2 = 0 <;> simp [orient,h]

@[simp] theorem orient_two (i : ℕ) (x : ℤ) : orient (i+2) x = orient i x := by
  rw [orient_succ,orient_succ,rev_rev]

theorem orient_mix (i j : ℕ) (x : ℤ) :
    orient j (orient i x) = x ∨ orient j (orient i x) = rev x := by
  by_cases hi : i%2 = 0 <;> by_cases hj : j%2 = 0 <;> simp [orient,hi,hj]

theorem orient_dist (i : ℕ) (x y : ℤ) : (orient i x - orient i y).natAbs = (x-y).natAbs := by
  unfold orient rev
  split <;> omega

theorem orient_size (i : ℕ) (x : ℤ) : (orient i x).natAbs ≤ x.natAbs+1 ∧
    x.natAbs ≤ (orient i x).natAbs+1 := by unfold orient rev; split <;> omega

namespace Plan

variable (p : Plan) {i j : ℕ} {a b x y : ℤ}

def Active (i : ℕ) (x : ℤ) := 0 ≤ x ∧ x ≤ 19*(p.V i x:ℤ)

def Fits (i : ℕ) (x : ℤ) := p.Active i (orient i x)

theorem fits_of_small (hx : 0 ≤ orient i x) (hb : (orient i x).natAbs ≤ p.K i) :
    p.Fits i x := ⟨hx,by have := p.large i (orient i x); omega⟩

theorem exists_stage (x : ℤ) : ∃ i, p.Fits i x := by
  let i := x.natAbs
  have hh := orient_size i x
  rcases le_or_gt 0 (orient i x) with h | h
  · exact ⟨i,p.fits_of_small h (by have := p.big i; unfold i at *; omega)⟩
  refine ⟨i+1,p.fits_of_small ?_ ?_⟩ <;> rw [orient_succ] <;> unfold rev
  · omega
  · have := p.big (i+1)
    unfold i at *
    omega

noncomputable def stage (x : ℤ) : ℕ := by
  classical
  exact Nat.find (p.exists_stage x)

theorem fits (x : ℤ) : p.Fits (p.stage x) x := by
  classical
  exact Nat.find_spec (p.exists_stage x)

theorem first (h : p.Fits i x) : p.stage x ≤ i := by
  classical
  exact Nat.find_min' (p.exists_stage x) h

noncomputable def visit (i : ℕ) (x : ℤ) := p.stage (orient i x)

theorem here (h : p.visit i x = i) : p.Active i x := by
  have he := p.fits (orient i x)
  change p.Active (p.visit i x) (orient (p.visit i x) (orient i x)) at he
  rwa [h,orient_twice] at he

theorem by_now (h : p.Active i x) : p.visit i x ≤ i := by
  apply p.first
  simpa only [Fits,orient_twice]

theorem present (h : i ≤ p.visit i x) (hx : p.Active i x) : p.visit i x = i :=
  le_antisymm (p.by_now hx) h

theorem small_next (h : p.stage x = i) :
    100 * (x.natAbs+2) < p.K (i+1) := by
  have h₀ := p.fits x
  rw [h] at h₀
  unfold Fits Active at h₀
  have := p.bound i (orient i x)
  have := orient_size i x
  have := p.jump i
  have := p.limit_large i
  have := p.depth i
  omega

theorem old (h : p.visit i x < i) : x.natAbs ≤ p.K i := by
  have := p.small_next (show p.stage (orient i x) = p.visit i x from rfl)
  have := p.inc.monotone (show p.visit i x+1 ≤ i from h)
  have := orient_size i x
  omega

theorem before_bound (h : p.visit i x ≤ i) : x.natAbs ≤ 19*p.limit i := by
  rcases h.eq_or_lt with he | ht
  · have := p.here he
    have := p.bound i x
    unfold Active at *
    omega
  · have := p.old ht
    have := p.limit_large i
    omega

/-- By the stage following an old positive point, its opposite-side
    neighbours back to the origin have already been placed. -/
theorem prior (ha : p.visit i a < i) (hx : x < 0) (hl : -a ≤ x) :
    p.visit i x < i := by
  let j := p.visit i a
  have hj : j < i := ha
  have hg : j+1 < i := by
    by_contra! h
    have he := (p.fits (orient i a)).1
    change 0 ≤ orient j (orient i a) at he
    have hji : i = j+1 := by omega
    rw [hji, orient_succ] at he
    have hor : orient j (rev (orient j a)) = rev a := by
      unfold orient
      split <;> simp
    rw [hor] at he
    unfold rev at he
    omega
  have hsame : orient j (orient i x) = x := by
    have he := (p.fits (orient i a)).1
    change 0 ≤ orient j (orient i a) at he
    unfold orient rev at *
    split_ifs at he ⊢ <;> omega
  refine lt_of_le_of_lt (p.first (i := j+1) (x := orient i x) (p.fits_of_small ?_ ?_)) hg
  · rw [orient_succ,hsame]
    unfold rev
    omega
  · have := p.small_next (show p.stage (orient i a) = j from rfl)
    have := orient_size i a
    rw [orient_succ,hsame]
    unfold rev
    omega

def Near (i : ℕ) (x : ℤ) := x.natAbs ≤ 200 * p.limit i

theorem negative (hf : i ≤ p.visit i x) (hn : p.Near i x) (hx : x < 0) :
    p.visit i x = i+1 := by
  have hu : p.visit i x ≤ i+1 := by
    apply p.first
    apply p.fits_of_small <;> rw [orient_succ,orient_twice] <;> unfold rev
    · omega
    · have := p.jump i
      unfold Near at hn
      omega
  have he : p.visit i x ≠ i := fun h => hx.not_ge (p.here h).1
  omega

theorem positive (hf : i ≤ p.visit i x) (hn : p.Near i x) (hx : 19*(p.V i x:ℤ) < x) :
    p.visit i x = i+2 := by
  have hu : p.visit i x ≤ i+2 := by
    apply p.first
    apply p.fits_of_small <;> rw [orient_two,orient_twice]
    · omega
    · have := p.jump i
      have : p.K (i+1) < p.K (i+2) := p.inc (by omega)
      unfold Near at hn
      omega
  have he : p.visit i x ≠ i := fun h => hx.not_ge (p.here h).2
  have he' : p.visit i x ≠ i+1 := by
    intro h
    have hi := (p.fits (orient i x)).1
    change 0 ≤ orient (p.visit i x) (orient i x) at hi
    rw [h,orient_succ,orient_twice] at hi
    unfold rev at hi
    omega
  omega

theorem outside (hf : i < p.visit i x) (hx : 0 ≤ x) : 19*(p.V i x:ℤ) < x := by
  by_contra! hu
  exact hf.not_ge (p.by_now ⟨hx,hu⟩)

theorem shallow {k : ℕ} (s : Split k x y) (hx : p.Near i x) (hy : p.Near i y) :
    k < p.K (i+1) := by
  have := p.jump i
  unfold Near at *
  exact p.close s (by omega)

end Plan

end Erdos195.Thin

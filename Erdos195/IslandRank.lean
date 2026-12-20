import Erdos195.Seam
import Erdos195.Enumerate

/-! # The limit in fixed coordinates -/

namespace Erdos195.Island

open Ray

def orient (i : ℕ) (x : ℤ) := if i%2 = 0 then x else rev x

theorem orient_succ (i : ℕ) (x : ℤ) : orient (i+1) x = rev (orient i x) := by
  by_cases hi : i%2 = 0
  · simp [orient, hi, show (i+1)%2 ≠ 0 by omega]
  · simp [orient, hi, show (i+1)%2 = 0 by omega]

theorem orient_third (i : ℕ) (a b : ℤ) :
    orient i (2*b-a) = 2*orient i b-orient i a := by
  unfold orient rev
  split <;> omega

theorem orient_last (i : ℕ) (a b : ℤ) :
    orient i (3*b-2*a) = 3*orient i b-2*orient i a := by
  unfold orient rev
  split <;> omega

namespace Chain

variable {T : ℕ} {g : ℕ → ℕ} (c : Chain T g) {a b : ℤ} {i j : ℕ}

def actual (i : ℕ) : Tape :=
  if i%2 = 0 then (c.s i).t else (c.s i).t.revTape

theorem coord (i : ℕ) (x : ℤ) : (c.actual i).p x = (c.s i).t.p (orient i x) := by
  unfold actual orient
  split <;> rfl

theorem coord_seen (i : ℕ) (x : ℤ) : (c.actual i).Seen x ↔ (c.s i).t.Seen (orient i x) := by
  unfold actual orient
  split <;> rfl

theorem succ_seen (i : ℕ) (x : ℤ) :
    (c.actual (i+1)).Seen x ↔ (c.s (i+1)).t.revTape.Seen (orient i x) := by
  rw [c.coord_seen, orient_succ]
  rfl

theorem succ_coord (i : ℕ) (x : ℤ) :
    (c.actual (i+1)).p x = (c.s (i+1)).t.revTape.p (orient i x) := by
  rw [c.coord, orient_succ]
  rfl

theorem grows (i : ℕ) : Grows (c.actual i) (c.actual (i+1)) := by
  by_cases hi : i%2 = 0
  · simpa only [actual, ite_eq_left hi, ite_eq_right (show (i+1)%2 ≠ 0 by omega)] using
      (c.step i).grows
  · simpa only [actual, ite_eq_right hi, ite_eq_left (show (i+1)%2 = 0 by omega),
      Tape.rev_rev] using (c.step i).grows.revTape

theorem later (h : i ≤ j) : Grows (c.actual i) (c.actual j) := by
  induction j, h using Nat.le_induction with
  | base => exact Grows.refl _
  | succ j _ ih => exact ih.trans (c.grows j)

theorem radius (i : ℕ) : i ≤ (c.s i).M := by
  induction i with
  | zero => omega
  | succ i ih =>
    have := (c.step i).large
    have := (c.step i).jump
    omega

theorem covers (i : ℕ) (x : ℤ) (hx : x.natAbs ≤ i) : (c.actual (i+2)).Seen x := by
  have hh : (orient i x).natAbs ≤ i+1 := by unfold orient rev; split <;> omega
  rcases le_or_gt 0 (orient i x) with h | h
  · apply (c.grows (i+1)).seen
    exact (c.succ_seen i x).mpr ((c.step i).cover _ h (by have := c.radius i; omega))
  · apply (c.succ_seen (i+1) x).mpr
    rw [orient_succ]
    apply (c.step (i+1)).cover
    · unfold rev
      omega
    · have := c.radius (i+1)
      unfold rev
      omega

def rank (x : ℤ) := (c.actual (x.natAbs+2)).p x

theorem fixed (h : (c.actual i).Seen a) : c.rank a = (c.actual i).p a := by
  rcases le_total i (a.natAbs+2) with hi | hi
  · exact (c.later hi).old a h
  · exact ((c.later hi).old a (c.covers _ _ le_rfl)).symm

theorem inj : Function.Injective c.rank := by
  intro x y he
  let i := x.natAbs+y.natAbs
  have hx := c.covers i x (by unfold i; omega)
  have hy := c.covers i y (by unfold i; omega)
  rw [c.fixed hx,c.fixed hy] at he
  exact (c.actual (i+2)).inj hx he

theorem earlier (h : c.rank a < c.rank b) (hb : (c.actual i).Seen b) :
    (c.actual i).Seen a ∧ (c.actual i).p a < (c.actual i).p b := by
  let j := i+a.natAbs
  have ha := c.covers j a (by unfold j; omega)
  have g := c.later (by unfold j; omega : i ≤ j+2)
  rw [c.fixed ha,c.fixed (g.seen hb)] at h
  exact g.earlier hb h

theorem ordered (h : c.rank a < c.rank b) (ha : (c.actual i).Seen a) :
    (c.actual i).p a < (c.actual i).p b := by
  by_cases hb : (c.actual i).Seen b
  · rwa [c.fixed ha,c.fixed hb] at h
  · exact lt_of_lt_of_le ha (not_lt.mp hb)

theorem first (x : ℤ) : ∃ i, (c.actual (i+1)).Seen x ∧ ¬(c.actual i).Seen x := by
  classical
  have h : ∃ i, (c.actual i).Seen x := ⟨_,c.covers _ _ le_rfl⟩
  have hf := Nat.find_spec h
  cases he : Nat.find h with
  | zero =>
    rw [he,c.coord_seen] at hf
    exact False.elim (c.init _ hf)
  | succ n =>
    exact ⟨n,by rwa [he] at hf,Nat.find_min h (show n < Nat.find h by omega)⟩

theorem mixed (h₁ : c.rank a < c.rank b) (h₂ : c.rank b < c.rank (2*b-a))
    (h₃ : c.rank (2*b-a) < c.rank (3*b-2*a)) :
    (0 ≤ b ∧ 2*b-a < 0) ∨ (b < 0 ∧ 0 ≤ 2*b-a) := by
  let i := (3*b-2*a).natAbs
  have hd := c.covers i (3*b-2*a) le_rfl
  obtain ⟨hc,hcd⟩ := c.earlier h₃ hd
  obtain ⟨hb,hbc⟩ := c.earlier h₂ hc
  have hab := (c.earlier h₁ hb).2
  have hp : ∃ e, Stable Set.univ (c.actual (i+2)) e ∧
                  Stable Set.univ (c.actual (i+2)).revTape (dual e) := by
    unfold actual
    split
    · exact ⟨_,(c.s _).pos,(c.s _).neg⟩
    · exact ⟨_,(c.s _).neg,by rw [Tape.rev_rev,dual_dual]; exact (c.s _).pos⟩
  obtain ⟨_,hp,hn⟩ := hp
  rcases le_or_gt 0 b with h | h
  · exact .inl ⟨h,lt_of_not_ge (fun hh => hp.forces (Set.mem_univ _) h hh hab hbc hcd)⟩
  refine .inr ⟨h,le_of_not_gt (fun hh => ?_)⟩
  have he : 2*rev b-rev a = rev (2*b-a) := by unfold rev; omega
  have he' : 3*rev b-2*rev a = rev (3*b-2*a) := by unfold rev; omega
  apply hn.forces (a := rev a) (b := rev b) (Set.mem_univ _)
    (by unfold rev; omega) (by unfold rev; omega)
  · simpa using hab
  · simpa [he] using hbc
  · simpa [he,he'] using hcd

end Chain
end Erdos195.Island

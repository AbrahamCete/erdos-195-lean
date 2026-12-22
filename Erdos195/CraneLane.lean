import Erdos195.BowFleet

/-! # Live ternary cylinders for the backward three-halves recurrence -/

namespace Erdos195.Crane
open Erdos195.Cable Finset

/-- A word of j valid inverse choices, without any time cut or positivity constraint. -/
def Live (s : Finset ℕ) : ℕ → ℤ → Prop
  | 0, _ => True
  | j+1, m => ∃ q ∈ s, ∃ t : ℤ, m = 3*t-q ∧ Live s j (2*t-q)

/-- At least two distinct low digits are available. -/
def Start (s : Finset ℕ) := ∃ a ∈ s, ∃ b ∈ s, a%3 ≠ b%3

/-- Each available offset has a partner which first differs at depth j. -/
def Split (s : Finset ℕ) (j : ℕ) := ∀ q ∈ s, ∃ r ∈ s,
  ∃ h : ℤ, h%3 ≠ 0 ∧ (r:ℤ) = q+3^j*h

variable {s : Finset ℕ} {j m n : ℕ} {x : ℤ}

theorem Live.shift (v : Live s j x) (h : ℤ) : Live s j (x+3^j*h) := by
  induction j generalizing x h with
  | zero => trivial
  | succ j ih =>
    obtain ⟨q,g,t,rfl,w⟩ := v
    refine ⟨q,g,t+3^j*h,by rw [pow_succ];ring,?_⟩
    convert ih w (2*h) using 1
    ring

theorem fixed {q : ℕ} (a : q ∈ s) (j : ℕ) : Live s j (-q) := by
  induction j with
  | zero => trivial
  | succ j ih => exact ⟨q,a,0,by ring,by simpa using ih⟩

/-- Above a live cylinder at least two of the three children remain live.
The same initial word works; only its continuation has to be chosen. -/
theorem Live.fork (v : Live s j x) (a : Start s) (h : ℤ) (p : h%3 ≠ 0) :
    Live s (j+1) x ∨ Live s (j+1) (x+3^j*h) := by
  induction j generalizing x h with
  | zero =>
    obtain ⟨u,i,w,k,r⟩ := a
    have e : (x+u)%3 = 0 ∨ (x+w)%3 = 0 ∨
        (x+h+u)%3 = 0 ∨ (x+h+w)%3 = 0 := by omega
    rw [pow_zero,one_mul]
    rcases e with e|e|e|e
    · exact .inl ⟨u,i,(x+u)/3,by omega,trivial⟩
    · exact .inl ⟨w,k,(x+w)/3,by omega,trivial⟩
    · exact .inr ⟨u,i,(x+h+u)/3,by omega,trivial⟩
    · exact .inr ⟨w,k,(x+h+w)/3,by omega,trivial⟩
  | succ j ih =>
    obtain ⟨q,g,t,rfl,w⟩ := v
    rcases ih w (2*h) (by omega) with l | r
    · exact .inl ⟨q,g,t,rfl,l⟩
    refine .inr ⟨q,g,t+3^j*h,by rw [pow_succ];ring,?_⟩
    convert r using 1
    ring

/-- Two simultaneous forks at depth j+1 make the live set invariant:
the partner offsets reach two different children of a live parent. -/
theorem Live.back (v : Live s (j+1) x) (a : Start s) (b : Split s (j+1)) :
    ∃ q ∈ s, ∃ t : ℤ, x = 3*t-q ∧ Live s (j+1) (2*t-q) := by
  obtain ⟨q,g,t,rfl,w⟩ := v
  obtain ⟨r,o,h,p,e⟩ := b q g
  rcases w.fork a (-h) (by omega) with l | u
  · exact ⟨q,g,t,rfl,l⟩
  refine ⟨r,o,t+3^j*h,by rw [e,pow_succ];ring,?_⟩
  convert u using 1
  rw [e,pow_succ];ring

end Erdos195.Crane

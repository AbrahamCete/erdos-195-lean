import Erdos195.RunEdge

/-! # A wave along one final run charges earlier run boundaries -/

open Finset

namespace Erdos195.Runs

variable {S : Finset ℤ} {p : Ranking} {w a b e d : ℤ} {s : Bool} {n K : ℕ}

private theorem Wave.trace (h : Wave p w a b s n)
    (test : ∀ i, a ≤ i → i < b → (e+d*i ∈ S ↔ p i ≤ p w))
    (z : ℤ) (hz : z < a) (opp : e+d*z ∈ S ↔ (!s) = true) :
    ∃ B : Finset ℤ, #B = n ∧ ∀ i ∈ B, z ≤ i ∧ e+d*i ∈ border S d := by
  induction h generalizing z with
  | nil => exact ⟨∅,rfl,by simp⟩
  | @step a b s n x lo hi label tail ih =>
    have h' : e+d*x ∈ S ↔ s = true := (test x lo hi).trans label
    obtain ⟨i,hzi,hix,hi'⟩ := flip S e d (show z < x by omega) (by
      rw [opp,h']
      cases s <;> simp)
    obtain ⟨B,hB,hC⟩ := ih (fun i hl hr => test i (by omega) hr)
      x (by omega) (by simpa using h')
    have miss : i ∉ B := fun hi => (not_le_of_gt hix) (hC i hi).1
    refine ⟨insert i B,by rw [card_insert_of_notMem miss,hB],?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact ⟨hzi,hi'⟩
    · have hq := hC j hj
      exact ⟨by omega,hq.2⟩

theorem cap_of_runs (hd : d ≠ 0)
    (test : ∀ i, a ≤ i → i < b → (e+d*i ∈ S ↔ p i ≤ p w))
    (hr : #(rim S d) ≤ K) : Cap p w a b s (2*K+1) := by
  intro n hw
  cases hw with
  | nil => omega
  | step x lo hi label tail =>
    obtain ⟨B,hB,hC⟩ := tail.trace (S := S) (e := e) (d := d)
      (fun i hl hh => test i (by omega) hh) x (by omega) (by
        rw [Bool.not_not]
        exact (test x lo hi).trans label)
    have h : #B ≤ #(border S d) := by
      apply card_le_card_of_injOn (fun i => e+d*i)
      · exact fun i hi => (hC i hi).2
      · intro i _ j _ he
        exact mul_left_cancel₀ hd (add_left_cancel he)
    have := border_le S d
    omega

end Erdos195.Runs

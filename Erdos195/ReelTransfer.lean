import Erdos195.ReelTable0
import Erdos195.ReelTable1
import Erdos195.ReelTable2
import Erdos195.ReelTable3
import Erdos195.ReelTrack
import Mathlib.Tactic.IntervalCases

/-!
# An interval of ranks that loses a point at every successful test

The bottom clock strictly increases even when the upper clock takes
the same physical site. This is why a non-strict pocket bound suffices.
-/

namespace Erdos195.Reel

theorem transfer {n : ℕ} (h : n < 32) : Yields n := by
  interval_cases n
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
  · exact pass4
  · exact pass5
  · exact pass6
  · exact pass7
  · exact pass8
  · exact pass9
  · exact pass10
  · exact pass11
  · exact pass12
  · exact pass13
  · exact pass14
  · exact pass15
  · exact pass16
  · exact pass17
  · exact pass18
  · exact pass19
  · exact pass20
  · exact pass21
  · exact pass22
  · exact pass23
  · exact pass24
  · exact pass25
  · exact pass26
  · exact pass27
  · exact pass28
  · exact pass29
  · exact pass30
  · exact pass31

variable {p : Ranking} {n : ℕ}

theorem Local.first (a : Local p n) (x : ℤ)
    (e : x ≠ 0) (lo : -58 ≤ x) (hi : x ≤ 58) : p 0 < p x := by
  have v := a 0 0 x (by decide) (by simp [Valid,low]) e
    (by simpa [stride] using lo) (by simpa [stride] using hi)
  simpa only [stride, one_mul, zero_add] using v.1

theorem Local.floor (a : Local p n) : p 0 < cap p (n%16) := by
  have b : ∀ i : Fin 16,
      ((pocket i.val).1 ≠ 0 ∧ -58 ≤ (pocket i.val).1 ∧ (pocket i.val).1 ≤ 58) ∧
      ((pocket i.val).2 ≠ 0 ∧ -58 ≤ (pocket i.val).2 ∧ (pocket i.val).2 ≤ 58) := by
    decide
  obtain ⟨⟨u,v,w⟩,⟨x,y,z⟩⟩ := b ⟨n%16,Nat.mod_lt _ (by decide)⟩
  exact lt_min (a.first _ u v w) (a.first _ x y z)

theorem Local.advance (a : Local p n) : p 0 < child p n 0 := by
  simpa [child] using a.first 1 (by decide) (by decide) (by decide)

/-- The clock of the second-child pocket can only fall. The phase
window moves by one level; its new last bit is unrestricted. -/
theorem Local.hold {s : Stream} (a : Local p (code s))
    (i : Function.Injective p) (h : FourFree p) :
    cap (child p (code s)) (code (tail s)%16) ≤ cap p (code s%16) := by
  rw [code_tail]
  exact transfer (code_lt s) p i h a

end Erdos195.Reel

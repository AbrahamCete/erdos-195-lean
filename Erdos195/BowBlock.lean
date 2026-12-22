import Erdos195.BowSquare

/-! # Finite constellations of anchors with full harmonic oscillation -/

namespace Erdos195.Bow
open Erdos195.Cable Erdos195.RayMerge Finset

variable {p : Ranking} {d : ℤ}

/-- At every anchor of an arbitrary finite translated pattern, and
throughout an entire two-sided progression of translations. The four
subseries need not be supported on the same steps. -/
theorem pattern (a : Function.Injective p) (h : FourFree p) (z : ℤ) (w : d ≠ 0)
    (F : ℕ → ℤ) (m : ℕ) :
    ∃ b : ℤ, ∀ n : ℤ, ∀ i : ℕ, i < m →
      Full p (z+d*(b+36^m*n)+F i) d := by
  induction m with
  | zero => exact ⟨0,fun _ _ lt => False.elim (by omega)⟩
  | succ m ih =>
    obtain ⟨r,g⟩ := ih
    have mp : 0 < (36:ℕ)^m := by positivity
    have big : d*((36:ℕ)^m:ℕ) ≠ 0 := mul_ne_zero w (by positivity)
    obtain ⟨s,v⟩ := square a h (z+d*r+F m) big
    refine ⟨r+36^m*s,fun n i l => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ l) with q|q
    · convert g (s+36*n) i q using 1
      rw [pow_succ];ring
    subst i
    apply Full.zoom _ mp
    convert v n using 1
    push_cast
    rw [pow_succ]
    ring

/-- An arithmetic progression of translations can itself be chosen
inside any requested congruence class. -/
theorem blocks (f : ℕ ≃ ℤ) : HasMonotoneAP f 4 ∨ ∀ (z d : ℤ), d ≠ 0 →
    ∀ m : ℕ, ∃ b : ℤ, ∀ n : ℤ, ∀ i : ℕ, i < m →
      Full f.symm (z+d*(b+36^m*n)+i) d := by
  refine or_iff_not_imp_left.mpr fun h z d w m => ?_
  exact pattern f.symm.injective ((fourFree_iff f).mpr h) z w (fun i => i) m

end Erdos195.Bow

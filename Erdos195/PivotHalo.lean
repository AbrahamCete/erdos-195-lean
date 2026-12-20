import Erdos195.PivotStencil
import Erdos195.Radius

/-!
# An outlier for each admissible scale

The inradius of the cut alone is relevant. Exceptional old points
outside the stencil, however many there are, do not disable the test.
-/

namespace Erdos195.Pivot

variable {p : Ranking} {n W T R : ℕ}

/-- The first strip of offsets occurs before all remote translates. -/
def Separated (p : Ranking) (W T : ℕ) :=
  W < T ∧ ∀ i u v : ℤ, i ≠ 0 → i.natAbs ≤ 59 → 0 ≤ u → u < W → 0 ≤ v → v < W →
    p v < p (i*T+u)

theorem separated (hp : Function.Injective p) (W : ℕ) :
    ∃ B, ∀ T ≥ B, Separated p W T := by
  obtain ⟨t,ht⟩ := horizon p W
  obtain ⟨M,hm⟩ := radius hp t
  refine ⟨M+W+1,fun T hT => ⟨by omega,?_⟩⟩
  intro i u v hn _ hu hu' hv hv'
  have hl := Nat.mul_le_mul_right T (show 1 ≤ i.natAbs from by omega)
  rw [← Int.natAbs_natCast T,← Int.natAbs_mul] at hl
  exact (ht v (by omega)).trans_le (hm _ (by omega))

def Outlier (p : Ranking) (n W T : ℕ) :=
  ∃ i u : ℤ, 60 ≤ i.natAbs ∧ i.natAbs ≤ 295 ∧ 0 ≤ u ∧ u < W ∧ p (i*T+u) < n

theorem hit_or_fork (hw : Works W) (hp : Function.Injective p) (hc : Closed p n)
    (ht : 2^W ∣ T) (hs : Separated p W T) (hr : Covers p n R)
    (hm : 12*T+W ≤ R) : Outlier p n W T ∨ Fork p n W T := by
  by_cases h : Outlier p n W T
  · exact Or.inl h
  refine Or.inr (hw hp hc ht ⟨hs.1,?_,?_,hs.2⟩)
  · intro i u hi hu hu'
    have hb := Nat.mul_le_mul_right T hi
    rw [← Int.natAbs_natCast T,← Int.natAbs_mul] at hb
    exact hr _ (by omega)
  · exact fun i u hi hi' hu hu' => le_of_not_gt (fun hl => h ⟨i,u,hi,hi',hu,hu',hl⟩)

theorem outliers : ∃ W : ℕ, 0 < W ∧ ∀ {p : Ranking}, Function.Injective p →
    ∃ B, ∀ {n R T : ℕ}, B ≤ T → 2^W ∣ T → 12*T+W ≤ R → Covers p n R →
    Closed p n → Unforked p n → Outlier p n W T := by
  obtain ⟨W,hw,h⟩ := stencil
  refine ⟨W,hw,?_⟩
  intro p hp
  obtain ⟨B,hB⟩ := separated hp W
  refine ⟨B,?_⟩
  intro n R T hb ht hm hr hc hu
  exact (hit_or_fork h hp hc ht (hB T hb) hr hm).resolve_right (hu _ _)

theorem outlier_bounds {i u : ℤ} (hi : 60 ≤ i.natAbs) (hi' : i.natAbs ≤ 295)
    (hu : 0 ≤ u) (hu' : u < W) (hm : 12*T+W ≤ R) :
    60*T < (i*T+u).natAbs + W ∧ (i*T+u).natAbs ≤ 25*R := by
  have hl := Nat.mul_le_mul_right T hi
  have hr := Nat.mul_le_mul_right T hi'
  rw [← Int.natAbs_natCast T,← Int.natAbs_mul] at hl hr
  omega

end Erdos195.Pivot

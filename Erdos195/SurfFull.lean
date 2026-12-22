import Erdos195.SurfSwath

/-! # Almost-everywhere recurrence on every arithmetic progression -/

namespace Erdos195.Surf
open Erdos195.Span Shoal Filter

def Full (p : Ranking) (C : ℤ) := ∀ r d : ℤ, 0 < d → ∀ L N J : ℕ,
  (trace (spread p C r d L N) J).size = 1

/-- At stage n, the residues whose path has met the test between
J and n, inclusive. The mesh of the witness itself is `2^j`,
not the possibly finer measurement mesh `2^n`. -/
noncomputable def met (P : Pattern) (J n : ℕ) := by
  classical
  exact (row (2^n)).filter ((trace P J).mark n)

variable {C r d x : ℤ} {L N J j n : ℕ} {p : Ranking} {P : Pattern}

theorem mem_met : x ∈ met P J n ↔ (0 ≤ x ∧ x < 2^n) ∧
    ∃ j, J ≤ j ∧ j ≤ n ∧ ∃ y, P j y ∧ 2^j ∣ y-x := by
  classical
  rw [met,Finset.mem_filter,mem_row];rfl

theorem area (P : Pattern) (J n : ℕ) :
    (trace P J).share n = ((met P J n).card:ℝ)/2^n := frac_card _ _

theorem Full.tend (w : Full p C) (r d : ℤ) (hd : 0 < d) (L N J : ℕ) :
    Tendsto (fun n => ((met (spread p C r d L N) J n).card:ℝ)/2^n)
      atTop (nhds 1) := by
  have ht := (trace (spread p C r d L N) J).tend
  rw [w r d hd L N J] at ht
  simp_rw [←area];exact ht

theorem Full.window (w : Full p C) (r d : ℤ) (hd : 0 < d)
    (L N J : ℕ) {ε : ℝ} (he : 0 < ε) : ∃ n ≥ J, ∀ i ≥ n,
    (1-ε)*2^i < ((met (spread p C r d L N) J i).card:ℝ) := by
  obtain ⟨n,hn⟩ := eventually_atTop.1
    ((w.tend r d hd L N J).eventually (lt_mem_nhds (sub_lt_self 1 he)))
  exact ⟨max J n,le_max_left _ _,fun i hi =>
    (lt_div_iff₀ (by positivity)).mp (hn i (le_trans (le_max_right _ _) hi))⟩

/-- A single finite alphabet of signed odd factors suffices
for almost every residue path on every lattice of every ranking.
No priorities, growth bounds or assumptions about clocks. -/
theorem surf : ∃ C : ℤ, 0 < C ∧ ∀ p : Ranking, Function.Injective p → FourFree p →
    Full p C := by
  obtain ⟨b,h,E,v⟩ := bureau
  exact ⟨2^(h+100),by positivity,fun _ => v.trace⟩

theorem permutation : ∃ C : ℤ, 0 < C ∧ ∀ f : ℕ ≃ ℤ,
    HasMonotoneAP f 4 ∨ Full f.symm C := by
  obtain ⟨C,hC,v⟩ := surf
  exact ⟨C,hC,fun f => or_iff_not_imp_left.mpr fun h4 =>
    v f.symm f.symm.injective ((fourFree_iff f).mpr h4)⟩

end Erdos195.Surf

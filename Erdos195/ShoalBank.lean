import Erdos195.ShoalOpposed

/-! # A comparison test with a mass allowance

Three levels of slack are enough for the octaves used to oppose phases.
The loss of a branch has already been paid by its absolute cell mass.
-/

namespace Erdos195.Shoal
open Beacon Chord Branch

structure Sheet (p : Ranking) (M : Budget) (w : Weight) (rule : Prop) : Prop where
  inj : Function.Injective p
  free : FourFree p
  nonneg : ∀ k r, 0 ≤ w k r
  bound : rule
  issue : ∀ (k : ℕ) (r x : ℤ), w k r * 2^k ≤ 8 → fee M k ≤ 2^k*x+r →
    ∃ D : ℤ, 6*(2^k*x+r) ≤ 2^k*D ∧ Ticket (zoom p k r) x D

abbrev Local (p : Ranking) (M : Budget) (w : Weight) := Sheet p M w (Weak w)
abbrev Solvent (p : Ranking) (M : Budget) (w : Weight) := Sheet p M w (Split w)

variable {p : Ranking} {M : Budget} {w : Weight} {k : ℕ} {r : ℤ}

private theorem Local.rich (h : Local p M w) (hc : w k r * 2^k ≤ 8) :
    Rich (zoom p k r) := by
  refine ⟨zoom_inj h.inj _ _,Surge.affine_free h.free _ _,max (fee M k-r) (2*|r|),?_⟩
  intro x hx
  rw [abs_eq_max_neg] at hx
  have he := le_mul_of_one_le_left (show 0 ≤ x by omega) (Grid.step (k := k))
  obtain ⟨D,hD,v⟩ := h.issue k r x hc (by omega)
  refine ⟨D,le_of_mul_le_mul_left ?_ (by positivity : 0 < (2:ℤ)^k),v⟩
  linarith [show -2*r ≤ x by omega]

private theorem Local.next (h : Local p M w) (j : ℤ) :
    w (k+1) (2^k*j+r) ≤ w k r :=
  h.bound _ _ _

theorem Local.shallow (h : Local p M w) (hc : w k r * 2^k ≤ 1) :
    Shallow (zoom p k r) := by
  refine ⟨h.rich (by linarith),?_,?_⟩
  · intro j
    rw [show child (zoom p k r) j = zoom p (k+1) (2^k*j+r) by
      funext x;unfold child zoom;congr 1;rw [pow_succ];ring]
    apply h.rich
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right (h.next (k := k) (r := r) j)
      (by positivity : 0 ≤ (2:ℝ)^k)]
  · intro j
    let s := 2^k*j+r
    rw [show lane (zoom p k r) j = zoom p (k+3) s by
      funext x;unfold lane zoom s;congr 1;rw [pow_add];ring]
    have he : w (k+3) s ≤ w k r := by
      have hh (i : ℕ) : w (i+1) s ≤ w i s := by simpa using h.next (k := i) (r := s) 0
      exact (hh (k+2)).trans ((hh (k+1)).trans (h.next j))
    apply h.rich
    rw [pow_add]
    linarith [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (2:ℝ)^k)]

theorem Local.grant (h : Local p M w) (g : Local (rev p) M (reverse w)) :
    Grant p M w := by
  refine ⟨h.inj,h.free,h.nonneg,h.bound,?_,.inr ?_⟩
  · intro k r hc
    apply (h.shallow hc).ready
    rw [show rev (zoom p k r) = zoom (rev p) k (-r) by
      funext x;unfold rev zoom;congr 1;ring]
    exact g.shallow (by simp only [reverse,neg_neg];exact hc)
  intro k r x hc hx
  obtain ⟨D,hD,v⟩ := h.issue k r x (by linarith) hx
  exact ⟨D,0,hD,v.short⟩

theorem Solvent.small (h : Solvent p M w) : Local p M w :=
  ⟨h.inj,h.free,h.nonneg,h.bound.weak h.nonneg,h.issue⟩

theorem Solvent.shallow (h : Solvent p M w) (hc : w k r * 2^k ≤ 1) :
    Shallow (zoom p k r) := h.small.shallow hc

theorem Solvent.fuel (h : Solvent p M w) (g : Solvent (rev p) M (reverse w)) :
    Fuel p M w := by
  have v := h.small.grant g.small
  exact ⟨h.inj,h.free,h.nonneg,h.bound,v.chart,v.serve⟩

theorem overrun (h : Solvent p M w) (g : Solvent (rev p) M (reverse w))
    (hm : 10^26 ≤ M.scale) (hc : w 0 0 * 2^28 ≤ 1) : False := by
  apply overdrawn hm (h.fuel g) (g.fuel ?_) hc
  rwa [show rev (rev p) = p by funext x;simp [rev],
    show reverse (reverse w) = w by funext k r;simp [reverse]]

end Erdos195.Shoal

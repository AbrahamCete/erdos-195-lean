import Erdos195.PrismDeadlines
import Erdos195.PrismPeriodic
import Erdos195.PrismCluster

/-! # Local price of a counterexample to the finite deadline test -/

namespace Erdos195.Prism
open Mantissa

variable {L : Ladder} {W : Finset ℤ}

theorem forced (hw : ¬ Feasible L.due W) (f : ℕ ≃ ℤ) (hc : Cuts L.R f) :
    ∃ w : Frame, w.Marked W ∧ w.Posted f.symm := by
  by_contra h
  exact hw ⟨f.symm,f.symm.injective.injOn,fun x _ => L.fits hc x,
    fun w hs hp => h ⟨w,hs,hp⟩⟩

def mask (L : Ladder) (W : Finset ℤ) (i : ℕ) :=
  (W.filter (fun x => L.R i ≤ mag x ∧ mag x < L.R (i+2))).image
    (fun x => mag x % (4*L.R (i+1)))

theorem sample_price (hw : ¬ Feasible L.due W) :
    ∃ i, L.R (i+1) < 4 ^ (mask L W i).card * L.R i := by
  by_contra! h
  have hc (i : ℕ) (x : ℤ) (hx : x ∈ W) (hl : L.R i ≤ mag x)
      (ht : mag x < L.R (i+2)) : mag x % (4*L.R (i+1)) ∈ mask L W i :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx,hl,ht⟩)
  obtain ⟨f,hf,hs⟩ := stencil L W (mask L W) h hc
  obtain ⟨w,hm,hp⟩ := forced hw f hf
  exact hs w hm hp

theorem generator_price (hw : ¬ Feasible L.due W) (E : ℕ → Finset Frame)
    (gen : ∀ i, Carry.Generates (fun w => w.Marked W ∧ w.Live L)
      (L.R i) (L.R (i+1)) (L.R (i+2)) (E i)) :
    ∃ i, L.R (i+1) < 7 ^ (E i).card * L.R i :=
  Carry.obstruction _ (fun w => w.Marked W) _ gen (forced hw)

/-- A bound chosen before seeing the sample may grow arbitrarily with
the old radius, not just with the layer index. -/
theorem overload (g : ℕ → ℕ → ℕ)
    (hg : L.Widens (fun i r => 4 ^ g i r * r)) (hw : ¬ Feasible L.due W) :
    ∃ i, g i (L.R i) < (mask L W i).card := by
  obtain ⟨i,hi⟩ := sample_price hw
  refine ⟨i,?_⟩
  by_contra! h
  exact not_lt.mpr ((Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 4) h)).trans (hg i)) hi

/-- The initial interval may be sampled in full. Only points in the
next two layers enter each of the subsequent tests. -/
theorem sparse_passes (g : ℕ → ℕ → ℕ)
    (hg : L.Widens (fun i r => 4 ^ g i r * r))
    (hw : ∀ i, (mask L W i).card ≤ g i (L.R i)) : Feasible L.due W := by
  by_contra h
  obtain ⟨i,hi⟩ := overload g hg h
  exact not_lt.mpr (hw i) hi

end Erdos195.Prism

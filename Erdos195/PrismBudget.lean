import Erdos195.PrismCarries

/-! # Exact cuts against any locally short list of arithmetic equations -/

namespace Erdos195.Prism
open Mantissa

namespace Frame

/-- Only orientations whose shell indices are nondecreasing can matter. -/
def Live (w : Frame) (L : Ladder) : Prop :=
  L.slot w.a ≤ L.slot w.b ∧ L.slot w.b ≤ L.slot w.c ∧ L.slot w.c ≤ L.slot w.d

theorem live_of_posted {L : Ladder} {f : ℕ ≃ ℤ} {w : Frame} (hc : Cuts L.R f)
    (hp : w.Posted f.symm) : w.Live L := by
  have monotone {x y : ℤ} (h : f.symm x < f.symm y) : L.slot x ≤ L.slot y := by
    have := (hc (L.slot y) y).mpr (mag_lt.mp (L.here y))
    exact (L.slot_le _ _).mpr (mag_lt.mpr ((hc _ x).mp (h.trans this)))
  exact ⟨monotone hp.1,monotone hp.2.1,monotone hp.2.2⟩

end Frame

namespace Carry

def Periodic (v : ℤ → ℤ) (U : ℕ) :=
  ∃ k : ℤ, ∀ x t : ℤ, v (x + 2*U*t) = v x + k*t

theorem plot_periodic {U : ℕ} (hu : 0 < U) (t q : ℕ) :
    Periodic (plot U t q) U := by
  refine ⟨2*q-(t:ℤ),fun x r => ?_⟩
  unfold plot slope
  rw [show (2*(q:ℤ)-t)*(2*(x+2*U*r)+1)+2*U =
    ((2*(q:ℤ)-t)*(2*x+1)+2*U) + 4*U*((2*(q:ℤ)-t)*r) by ring,
    Int.add_mul_ediv_left _ _ (by omega)]

theorem Periodic.sub {U : ℕ} {u v : ℤ → ℤ} (hu : Periodic u U)
    (hv : Periodic v U) : Periodic (fun x => u x-v x) U := by
  obtain ⟨k,hk⟩ := hu
  obtain ⟨l,hl⟩ := hv
  refine ⟨k-l,fun x r => ?_⟩
  simp only [hk,hl]; ring

/-- The arithmetic equations on the test family need only follow from
these generators. A generator need not itself be a test. -/
def Generates (F : Frame → Prop) (R U V : ℕ) (E : Finset Frame) : Prop :=
  ∀ v : ℤ → ℤ, Periodic v U → (∀ x, mag x < R → v x = 0) →
    (∀ w ∈ E, w.Linear v) →
    ∀ w, F w → w.Inside V → w.Linear v

theorem pair {U T : ℕ} (hu : 0 < U) (E : Finset Frame) (hn : 7 ^ E.card ≤ T) :
    ∃ i j : ℕ, j < i ∧ i ≤ T ∧
      ∀ w ∈ E, w.Linear (fun x => plot U T i x - plot U T j x) := by
  classical
  let Q (i : ℕ) (w : E) := digit hu T i w.val
  have hr : Fintype.card (↥E → Fin 7) ≤ T := by
    rwa [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  obtain ⟨i,j,hj,hi,he⟩ := collide T hr Q
  exact ⟨i,j,hj,hi,fun w hw => linear hu w (congrFun he ⟨w,hw⟩)⟩

theorem chart {F : Frame → Prop} {R U V : ℕ} (hu : 0 < U)
    (E : Finset Frame) (cost : 7 ^ E.card * R ≤ U) (gen : Generates F R U V E) :
    Nonempty (Chart F R U V) := by
  obtain ⟨i,j,hj,hi,h⟩ := pair hu E (le_refl _)
  let v (x : ℤ) := plot U (7 ^ E.card) i x - plot U (7 ^ E.card) j x
  have ho : ∀ x, mag x < R → v x = 0 := by
    intro x hx
    unfold v
    rw [initial hu cost hi hx,initial hu cost (hj.le.trans hi) hx, sub_zero]
  exact ⟨v,ho,fun _ => separate hu hj,gen v ((plot_periodic hu _ _).sub (plot_periodic hu _ _)) ho h⟩

theorem list (L : Ladder) (F : Frame → Prop) (E : ℕ → Finset Frame)
    (cost : ∀ i, 7 ^ (E i).card * L.R i ≤ L.R (i+1))
    (gen : ∀ i, Generates (fun w => F w ∧ w.Live L) (L.R i) (L.R (i+1)) (L.R (i+2)) (E i)) :
    ∃ f : ℕ ≃ ℤ, Cuts L.R f ∧ Excludes F f.symm := by
  have P : L.Atlas (fun w => F w ∧ w.Live L) :=
    fun i => Classical.choice
      (chart (by have := L.big (i+1); omega) (E i) (cost i) (gen i))
  obtain ⟨f,hc,h⟩ := L.model P
  exact ⟨f,hc,fun w hw hp => h w ⟨hw,Frame.live_of_posted hc hp⟩ hp⟩

theorem short_list (L : Ladder) (F : Frame → Prop) (E : ℕ → Finset Frame)
    (cost : ∀ i, 7 ^ (E i).card * L.R i ≤ L.R (i+1))
    (cover : ∀ i w, F w → w.Live L → w.Inside (L.R (i+2)) →
      ¬ w.Inside (L.R i) → w ∈ E i) :
    ∃ f : ℕ ≃ ℤ, Cuts L.R f ∧ Excludes F f.symm := by
  apply list L F E cost
  intro i v _ hv he w hw hin
  by_cases h : w.Inside (L.R i)
  · unfold Frame.Linear
    rw [hv _ h.1,hv _ h.2.1,hv _ h.2.2.1,hv _ h.2.2.2]
    omega
  exact he w (cover i w hw.1 hw.2 hin h)

/-- Every forcing list incurs a logarithmic cost somewhere, even if
the obstruction may use any number of the exact cuts. -/
theorem obstruction (L : Ladder) (F : Frame → Prop) (E : ℕ → Finset Frame)
    (gen : ∀ i, Generates (fun w => F w ∧ w.Live L) (L.R i) (L.R (i+1)) (L.R (i+2)) (E i))
    (forces : ∀ f : ℕ ≃ ℤ, Cuts L.R f → ∃ w, F w ∧ w.Posted f.symm) :
    ∃ i, L.R (i+1) < 7 ^ (E i).card * L.R i := by
  by_contra! h
  obtain ⟨f,hf,hs⟩ := list L F E h gen
  obtain ⟨w,hw,hp⟩ := forces f hf
  exact hs w hw hp

end Carry
end Erdos195.Prism

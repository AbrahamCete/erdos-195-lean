import Erdos195.PrismBudget

/-! # Charging the carry budget only once per pair of residues -/

namespace Erdos195.Prism.Carry
open Mantissa

def Same (U : ℕ) (u w : Frame) : Prop :=
  (2*(U:ℤ)) ∣ w.a-u.a ∧ (2*(U:ℤ)) ∣ w.b-u.b

variable {U : ℕ} {u w : Frame} {v : ℤ → ℤ}

theorem Periodic.transfer (hv : Periodic v U)
    (hu : u.Linear v) (h : Same U u w) : w.Linear v := by
  obtain ⟨k,hk⟩ := hv
  obtain ⟨⟨s,hs⟩,t,ht⟩ := h
  have ha := sub_eq_iff_eq_add'.mp hs
  have hb := sub_eq_iff_eq_add'.mp ht
  have hc : w.c = u.c + 2*U*(2*t-s) := by
    rw [w.third, u.third, ha, hb]; ring
  have hd : w.d = u.d + 2*U*(3*t-2*s) := by
    rw [w.fourth, u.fourth, ha, hb]; ring
  unfold Frame.Linear
  rw [ha,hb,hc,hd,hk,hk,hk,hk,hu.1,hu.2]
  constructor <;> ring

theorem Periodic.constant (hv : Periodic v U)
    (h : (2*(U:ℤ)) ∣ w.b-w.a) : w.Linear v := by
  obtain ⟨k,hk⟩ := hv
  obtain ⟨t,ht⟩ := h
  have hb := sub_eq_iff_eq_add'.mp ht
  have hc : w.c = w.a + 2*U*(2*t) := by rw [w.third, hb]; ring
  have hd : w.d = w.a + 2*U*(3*t) := by rw [w.fourth, hb]; ring
  unfold Frame.Linear
  rw [hb,hc,hd,hk,hk,hk]
  constructor <;> ring

/-- All starts for step zero modulo `2*U` and every lift of every
old frame are free. Other residue pairs may be represented once. -/
def Accounted (R U : ℕ) (E : Finset Frame) (w : Frame) : Prop :=
  (2*(U:ℤ)) ∣ w.b-w.a ∨ ∃ u, (u ∈ E ∨ u.Inside R) ∧ Same U u w

theorem periodic (L : Ladder) (F : Frame → Prop) (E : ℕ → Finset Frame)
    (cost : ∀ i, 7 ^ (E i).card * L.R i ≤ L.R (i+1))
    (cover : ∀ i w, F w → w.Live L → w.Inside (L.R (i+2)) →
      Accounted (L.R i) (L.R (i+1)) (E i) w) :
    ∃ f : ℕ ≃ ℤ, Cuts L.R f ∧ Excludes F f.symm := by
  apply list L F E cost
  intro i v hp hv he w hw hin
  rcases cover i w hw.1 hw.2 hin with h | ⟨u,h,hu⟩
  · exact hp.constant h
  refine hp.transfer ?_ hu
  rcases h with h | h
  · exact he _ h
  unfold Frame.Linear
  rw [hv _ h.1,hv _ h.2.1,hv _ h.2.2.1,hv _ h.2.2.2]
  omega

end Erdos195.Prism.Carry

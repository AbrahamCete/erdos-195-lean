import Erdos195.PrismBarrier

/-! # Why the projection criterion cannot simply be imposed on every frame -/

namespace Erdos195.Prism
open Mantissa

private theorem slot_mono (L : Ladder) {x y : ℤ} (h : mag x ≤ mag y) :
    L.slot x ≤ L.slot y :=
  (L.slot_le _ _).mpr (h.trans_lt (L.here _))

theorem no_full_chart (L : Ladder) (i : ℕ) :
    ¬ Nonempty (Chart (fun w => w.Live L) (L.R i) (L.R (i+1)) (L.R (i+2))) := by
  rintro ⟨P⟩
  have hr := L.big i
  have hu := L.big (i+1)
  have hg : 5 * L.R (i+1) ≤ L.R (i+2) := L.gap (i+1)
  have e : ∀ n : ℕ, n ≤ L.R (i+1) → P.plot (n-1 : ℤ) = 0 ∧ P.plot n = 0 := by
    intro n
    induction n with
    | zero =>
      exact fun _ => ⟨P.old _ (mag_lt.mpr ⟨by omega,by omega⟩),
        P.old _ (mag_lt.mpr ⟨by omega,by omega⟩)⟩
    | succ n ih =>
      intro hn
      obtain ⟨ha,hb⟩ := ih (by omega)
      let w : Frame := ⟨(n:ℤ)-1,n,n+1,n+2,by omega,by omega,by omega⟩
      have hl : w.Live L := by
        refine ⟨slot_mono L ?_,slot_mono L ?_,slot_mono L ?_⟩ <;>
          simp only [w,mag] <;> split_ifs <;> omega
      have hv : w.Inside (L.R (i+2)) := by
        simp only [Frame.Inside,w,mag_lt]
        omega
      have hc : P.plot ((n:ℤ)+1) = 2*P.plot n-P.plot ((n:ℤ)-1) :=
        (P.preserves w hl hv).1
      rw [Nat.cast_succ,add_sub_cancel_right]
      exact ⟨hb,by omega⟩
  have := mag_lt.mp (P.fresh _ (e _ (le_refl _)).2)
  omega

end Erdos195.Prism

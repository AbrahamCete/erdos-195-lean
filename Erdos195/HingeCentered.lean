import Erdos195.HingeIntervals
import Erdos195.CutBands

/-!
The hinge test uses the entire next exterior, not just closure through
the larger cut. On concentric intervals the two price tests combine.
-/

namespace Erdos195.CutBand

theorem sevenfold {p : Ranking} {r s : ℤ} {m n : ℕ}
    (hi : Function.Injective p) (hf : FourFree p) (hr : At p m r) (hs : At p n s)
    (h₀ : 512 ≤ r) (hrs : r < s) : 7*r < s := by
  have h := separation hi hr hs (closed_of_fourFree hi hf _) (by omega) hrs
  have hmn : m ≤ n := by
    have := hr r
    have := hs r
    omega
  have hu : Hinge.Approx p m (-r) r ∅ := fun x _ => hr x
  have hv : Hinge.Approx p n (-s) s ∅ := fun x _ => hs x
  have := Hinge.interval_jump hi hf hu hv hmn (by omega)
  omega

end Erdos195.CutBand

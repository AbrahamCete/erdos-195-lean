import Erdos195.BridgeEdge

/-! # Feeding an arbitrary bridge with a rise on each side -/

namespace Erdos195.Flare
open Direction

/-- It suffices to be able to join two short strips in the given residue class. -/
def Connect (p : Ranking) (x y H q r : ℤ) : Prop :=
  x+4*H < y →
  (∀ z, x < z → z ≤ x+2*H → q ∣ z-r → p x < p z) →
  (∀ z, y-2*H ≤ z → z < y → q ∣ z-r → p z < p y) → p x < p y

variable {p : Ranking} {O H x y g : ℤ}

theorem Connect.arriving (h : Connect p x y H (2*g) (y-g))
    (w : Corridor (fun x y => p x < p y) O H) (ho : O ≤ x) (hxy : x < y)
    (hp : x%2 ≠ y%2)
    (hg : 0 < g) (he : g%2 = 0) (hb : g ≤ H)
    (hi : p x < p (x+1)) (hj : p (y-g) < p y) : p x < p y := by
  by_cases hu : y-x ≤ 4*H
  · exact w.right_one ho hxy hu hp hi
  apply h (by omega)
  · rintro z hz hz' ⟨k,hk⟩
    rw [show 2*g*k = 2*(g*k) by ring] at hk
    exact w.right_one ho hz (by omega) (by omega) hi
  · rintro z hz hz' ⟨k,hk⟩
    have hc : g*(1-2*k) = y-z := by rw [show g*(1-2*k) = g-2*g*k by ring]; omega
    have ht := pos_of_mul_pos_right (show 0 < g*(1-2*k) by omega) hg.le
    have hr := w.left (ho.trans hxy.le) hg (by omega) hj ht (by omega) (by omega)
    rwa [show y-g*(1-2*k) = z by omega] at hr

theorem Connect.leaving (h : Connect p x y H (2*g) (x+g))
    (w : Corridor (fun x y => p x < p y) O H) (ho : O ≤ x) (hxy : x < y)
    (hp : x%2 ≠ y%2)
    (hg : 0 < g) (he : g%2 = 0) (hb : g ≤ H)
    (hi : p x < p (x+g)) (hj : p (y-1) < p y) : p x < p y := by
  by_cases hu : y-x ≤ 4*H
  · exact w.left_one ho hxy hu hp hj
  apply h (by omega)
  · rintro z hz hz' ⟨k,hk⟩
    have hc : g*(1+2*k) = z-x := by rw [show g*(1+2*k) = g+2*g*k by ring]; omega
    have ht := pos_of_mul_pos_right (show 0 < g*(1+2*k) by omega) hg.le
    have hr := w.right ho hg (by omega) hi ht (by omega) (by omega)
    rwa [show x+g*(1+2*k) = z by omega] at hr
  · rintro z hz hz' ⟨k,hk⟩
    rw [show 2*g*k = 2*(g*k) by ring] at hk
    exact w.left_one (by omega) hz' (by omega) (by omega) hj

end Erdos195.Flare

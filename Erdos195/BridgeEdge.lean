import Erdos195.Conveyor

/-!
# Comparing opposite bits by means of one same-bit neighbour

Only one endpoint needs a comparison in its child. The other needs
a single unit comparison. No conditions are placed on intermediate bits.
-/

namespace Erdos195.Direction.Corridor

variable {R : RelationZ} {O H x y g : ℤ} {n : ℕ}

theorem right_one (w : Corridor R O H) (ho : O ≤ x) (hxy : x < y)
    (hu : y-x ≤ 4*H) (hp : x%2 ≠ y%2) (hr : R x (x+1)) : R x y := by
  have hh := w.pos
  have := w.right ho (by decide : (0:ℤ) < 1) (by omega)
    hr (by omega : 0 < y-x) (by omega) (by omega)
  rwa [show x+1*(y-x) = y by omega] at this

theorem left_one (w : Corridor R O H) (ho : O ≤ x) (hxy : x < y)
    (hu : y-x ≤ 4*H) (hp : x%2 ≠ y%2) (hr : R (y-1) y) : R x y := by
  have hh := w.pos
  have := w.left (ho.trans hxy.le) (by decide : (0:ℤ) < 1) (by omega)
    hr (by omega : 0 < y-x) (by omega) (by omega)
  rwa [show y-1*(y-x) = x by omega] at this

theorem arriving (w : Corridor R O H) (ho : O ≤ x) (hxy : x < y)
    (hd : y-x ≤ 2^n*2^n) (hp : x%2 ≠ y%2)
    (hg : 0 < g) (he : g%2 = 0) (hb : 2*g*2^n ≤ H)
    (hi : R x (x+1)) (hj : R (y-g) y) : R x y := by
  by_cases hu : y-x ≤ 4*H
  · exact w.right_one ho hxy hu hp hi
  have := le_mul_of_one_le_right (by omega : 0 ≤ 2*g)
    (one_le_pow₀ (by decide : (1:ℤ) ≤ 2) (n := n))
  apply w.fast_link ho (by omega) hb (by omega) hd (y-g)
  · rintro z hz hz' ⟨k,hk⟩
    rw [show 2*g*k = 2*(g*k) by ring] at hk
    exact w.right_one ho hz (by omega) (by omega) hi
  · rintro z hz hz' ⟨k,hk⟩
    have hc : g*(1-2*k) = y-z := by rw [show g*(1-2*k) = g-2*g*k by ring]; omega
    have ht := pos_of_mul_pos_right (show 0 < g*(1-2*k) by omega) hg.le
    have hr := w.left (ho.trans hxy.le) hg (by omega) hj ht (by omega) (by omega)
    rwa [show y-g*(1-2*k) = z by omega] at hr

theorem leaving (w : Corridor R O H) (ho : O ≤ x) (hxy : x < y)
    (hd : y-x ≤ 2^n*2^n) (hp : x%2 ≠ y%2)
    (hg : 0 < g) (he : g%2 = 0) (hb : 2*g*2^n ≤ H)
    (hi : R x (x+g)) (hj : R (y-1) y) : R x y := by
  by_cases hu : y-x ≤ 4*H
  · exact w.left_one ho hxy hu hp hj
  have := le_mul_of_one_le_right (by omega : 0 ≤ 2*g)
    (one_le_pow₀ (by decide : (1:ℤ) ≤ 2) (n := n))
  apply w.fast_link ho (by omega) hb (by omega) hd (x+g)
  · rintro z hz hz' ⟨k,hk⟩
    have hc : g*(1+2*k) = z-x := by rw [show g*(1+2*k) = g+2*g*k by ring]; omega
    have ht := pos_of_mul_pos_right (show 0 < g*(1+2*k) by omega) hg.le
    have hr := w.right ho hg (by omega) hi ht (by omega) (by omega)
    rwa [show x+g*(1+2*k) = z by omega] at hr
  · rintro z hz hz' ⟨k,hk⟩
    rw [show 2*g*k = 2*(g*k) by ring] at hk
    exact w.left_one (by omega) hz' (by omega) (by omega) hj

end Erdos195.Direction.Corridor

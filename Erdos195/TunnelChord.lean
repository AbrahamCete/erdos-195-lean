import Erdos195.TunnelGate

/-!
# A chord in a finite directional order

The first differing bit supplies the mesh. The witness at the other
endpoint can be on either side. Its *physical* distance, not the
length of the chord or the size of the interval, pays for both margins.
-/

namespace Erdos195.Direction.Tunnel

variable {R : RelationZ} {L H x y z q n m : ℤ}

private theorem unit (w : Window R L H) (hxy : x < y) (hp : x%2 ≠ y%2)
    (he : z%2 = y%2) (hl : L ≤ x-4* |z-y| *pad) (hu : y+4* |z-y| *pad ≤ H)
    (hi : R x (x+1)) (hj : R z y) : R x y := by
  have hn : z ≠ y := by rintro rfl; exact w.asymm hj hj
  rcases lt_or_gt_of_ne hn with h|h
  · rw [abs_of_neg (by omega : z-y < 0),neg_sub] at hl hu
    exact arriving w hxy hp (by omega : 0 < y-z) (by omega) hl hu hi
      (by rwa [show y-(y-z) = z by omega])
  rw [abs_of_pos (by omega : 0 < z-y)] at hl hu
  have hh : z-y ≤ 4*(z-y)*pad := by unfold pad; omega
  have hr := w.either (a := y-(z-y)) (by omega) (by omega : 0 < z-y) (by omega)
  rw [show y-(z-y)+(z-y) = y by omega,show y-(z-y)+2*(z-y) = z by omega] at hr
  exact arriving w hxy hp (by omega : 0 < z-y) (by omega) hl hu hi
    (hr.resolve_right (w.asymm hj))

/-- A nonminimal right endpoint gives an arbitrarily distant comparison
on the first-split lattice. -/
theorem chord (w : Window R L H) (hq : 0 < q) (hn : 0 < n) (hp : n%2 = 1)
    (he : y = x+q*n) (hm : m%2 = 0) (hz : z = y+q*m)
    (hl : L ≤ x-4* |z-y| *pad) (hu : y+4* |z-y| *pad ≤ H)
    (hi : R x (x+q)) (hj : R z y) : R x y := by
  have hd : |z-y| = q* |n+m-n| := by
    rw [hz,add_sub_cancel_left,add_sub_cancel_left]
    rcases le_total 0 m with h|h
    · rw [abs_of_nonneg h,abs_of_nonneg (mul_nonneg hq.le h)]
    · rw [abs_of_nonpos h,abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hq.le h),mul_neg]
  rw [hd] at hl hu
  have hw := w.affine x hq (A := 0-4* |n+m-n| *pad) (B := n+4* |n+m-n| *pad)
    (by rw [show x+q*(0-4* |n+m-n| *pad) = x-4*(q* |n+m-n|)*pad by ring]; exact hl)
    (by rw [show x+q*(n+4* |n+m-n| *pad) = x+q*n+4*(q* |n+m-n|)*pad by ring,← he]; exact hu)
  have hc := unit hw (z := n+m) hn (by omega) (by omega) le_rfl le_rfl
    (by simpa using hi) (by simpa only [mul_add,← add_assoc,← he,← hz] using hj)
  simpa only [mul_zero,add_zero,← he] using hc

/-- Dual: a nonmaximal left endpoint and an incoming edge at the right. -/
theorem reverse_chord (w : Window R L H) (hq : 0 < q) (hn : 0 < n) (hp : n%2 = 1)
    (he : y = x+q*n) (hm : m%2 = 0) (hz : z = x+q*m)
    (hl : L ≤ x-4* |z-x| *pad) (hu : y+4* |z-x| *pad ≤ H)
    (hi : R x z) (hj : R (y-q) y) : R x y := by
  have hd : |-z- -x| = |z-x| := by rw [show -z- -x = -(z-x) by ring,abs_neg]
  have hc := chord w.dual (x := -y) (y := -x) (z := -z) hq hn hp
    (by omega) (show (-m)%2 = 0 by omega) (by rw [mul_neg]; omega)
    (by rw [hd]; omega) (by rw [hd]; omega)
    (by simpa only [neg_neg,show -(-y+q) = y-q by omega] using hj) (by simpa using hi)
  simpa using hc

end Erdos195.Direction.Tunnel

import Erdos195.ChordLift
import Erdos195.Binary
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Ring.Abs

/-! # A logarithmic stride test for the order of long odd chords -/

namespace Erdos195.Chord

variable {p : Ranking} {X d D x y z : ℤ} {k : ℕ}

theorem logarithmic (hp : Function.Injective p) (h4 : Guard p X (9*X) (4*D*(k+1)))
    (hx : X = 2^k) (hf : Flat p X (9*X) (4*D*(k+1)))
    (hd : 0 < d) (pd : Dyadic d) (he : d ≤ D) (ha : Band (2*X) (8*X) x) (hb : Band (2*X) (8*X) y)
    (hr : y = x+d*z) (ho : z%2 = 1) (hg : 256*|y-x| ≤ X) :
    p x < p y ↔ Fast p d x := by
  let n := Nat.log 2 (k+1)+1
  have hn : k ≤ 2^n :=
    (Nat.le_succ k).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k+1)).le
  have h₀ : (2:ℤ)^n ≤ 2*(k+1) := by
    unfold n
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.pow_log_le_self 2 (show k+1 ≠ 0 by omega)) (by decide)
  have he' : 2*d*2^n ≤ 4*D*(k+1) := by
    have := mul_le_mul_of_nonneg_left h₀ hd.le
    have := mul_le_mul_of_nonneg_right he (show 0 ≤ (k:ℤ)+1 by positivity)
    linarith
  have hz : 1 ≤ |z| := by rw [abs_eq_max_neg]; omega
  have ht : |y-x| = d*|z| := by rw [hr,add_sub_cancel_left,abs_mul,abs_of_pos hd]
  rw [ht] at hg
  have h₁ : |z| ≤ (2:ℤ)^(2^n) := by
    have hh := le_mul_of_one_le_left (abs_nonneg z) (show 1 ≤ d by omega)
    have hu := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hn
    omega
  have hh := amplify hp n (h4.restrict le_rfl le_rfl he') (hf.weaken he') hd pd hz (by decide : (2:ℤ) ≤ 2) h₁
  have hs : 128*d*|z| * 2 ≤ X := by linarith
  have ix := ha.shrink (show X+128*d*|z| * 2 ≤ 2*X by omega)
    (show 8*X ≤ 9*X-128*d*|z| * 2 by omega)
  have iy := hb.shrink (show X+128*d*|z| * 2 ≤ 2*X by omega)
    (show 8*X ≤ 9*X-128*d*|z| * 2 by omega)
  refine ⟨fun hxy => ?_,hh x y z ix iy hr ho le_rfl⟩
  by_contra ht'
  have hu : d ≤ 4*D*(k+1) := he.trans (by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ (k:ℤ)+1 by omega)
      (show 0 ≤ D by omega)
    linarith)
  have hx' : 0 < X := by rw [hx]; positivity
  have fy := (hf.toggle hd pd hu (ha.shrink (by omega) (by omega))
    (hb.shrink (by omega) (by omega)) hr ho).mpr ht'
  exact (not_lt.mpr hxy.le) (hh y x (-z) iy ix (by rw [hr]; ring)
    (by omega) (by rw [abs_neg]) fy)

/-- Shifting one end of an old comparison by a multiple of the
tested residue count cannot reverse it, even over long distances. -/
theorem move {m : ℕ} (hp : Function.Injective p) (h4 : Guard p X (9*X) (4*D*(k+1)))
    (hx : X = 2^k) (hf : Flat p X (9*X) (4*D*(k+1))) (hD : D = 2^m)
    (ha : Band (2*X) (8*X) x) (hb : Band (2*X) (8*X) y)
    (hc : Band (2*X) (8*X) z) (hu : |y-x| < D) (hv : D ∣ z-y)
    (hg : 256*|y-x| ≤ X) (hg' : 256*|z-x| ≤ X) (hne : x ≠ y) :
    p x < p y ↔ p x < p z := by
  obtain ⟨j,r,a,b,_,_,hp',h₁,h₂⟩ := first_split x y hne
  have he : y = x+2^j*(b-a) := by rw [h₁,h₂]; ring
  have hd : (2:ℤ)^j ≤ |y-x| := by
    rw [he,add_sub_cancel_left,abs_mul,abs_of_pos (by positivity : 0 < (2:ℤ)^j)]
    exact le_mul_of_one_le_right (by positivity) (by rw [abs_eq_max_neg]; omega)
  have hj : j+1 ≤ m := by
    have hh : (2:ℤ)^j < 2^m := hd.trans_lt (by rwa [← hD])
    exact (pow_lt_pow_iff_right₀ (by decide : (1:ℤ) < 2)).mp hh
  have he' : (2:ℤ)^j ≤ D := hd.trans hu.le
  have hs := logarithmic hp h4 hx hf (by positivity) ⟨j,rfl⟩ he' ha hb he (by omega) hg
  obtain ⟨t,ht⟩ := dvd_trans (show (2:ℤ)^(j+1) ∣ D by rw [hD]; exact pow_dvd_pow _ hj) hv
  rw [pow_succ] at ht
  have hz : z = x+2^j*((b-a)+2*t) := by
    calc
      z = y + (z-y) := by ring
      _ = _ := by rw [ht,he]; ring
  exact hs.trans (logarithmic hp h4 hx hf (by positivity) ⟨j,rfl⟩ he' ha hc hz (by omega) hg').symm

end Erdos195.Chord

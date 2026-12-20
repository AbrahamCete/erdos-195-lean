import Erdos195.RadialCertificate
import Erdos195.Sharp

/-! # The 81-point threshold and its affine consequences -/

namespace Erdos195
namespace Distortion

def word : List ℤ :=
  [0, 3, -2, -1, 1, 2, -8, -9, -3, -12, -11, -10, -7, -5, -6, -4, 12, 10, 11,
   7, 9, 6, 4, 8, 5, -30, -33, -32, -29, -31, -21, -20, -39, -36, -35, -34, -23,
   -38, -22, -27, -26, -28, -18, -19, -37, -24, -25, -15, -17, -14, -13, -16, 28,
   30, 29, 37, 36, 33, 31, 34, 32, 38, 39, 35, 21, 20, 22, 26, 27, 18, 19, 24,
   23, 14, 25, 15, 13, 17, 16]

def p := Radius.fromWord word

private theorem covers (x : ℤ) (hx : x.natAbs ≤ 39) : x ∈ word := by
  have hall : ∀ i ∈ List.range 79, (i:ℤ)-39 ∈ word := by decide +kernel
  simpa [show ((x+39).toNat : ℤ) = x+39 by omega] using
    hall (x+39).toNat (List.mem_range.mpr (by omega))

set_option maxHeartbeats 3200000 in
theorem radial : Radial p 39 := by
  have test : ∀ a ∈ word, ∀ b ∈ word, 3*a.natAbs < b.natAbs → p a < p b := by
    decide +kernel
  exact fun a b hb h => test a (covers a (by omega)) b (covers b hb) h

set_option maxHeartbeats 3200000 in
theorem free : WindowFree p 39 := by
  have test : ∀ a ∈ word, ∀ b ∈ word, (3*b-2*a).natAbs ≤ 39 →
      p a < p b → p b < p (2*b-a) → p (2*b-a) < p (3*b-2*a) → False := by
    decide +kernel
  exact fun a b ha hd => test a (covers a ha) b (covers b (by omega)) hd

end Distortion

/-- Among finite windows with the factor-three radial condition, radius 39
is attainable but radius 40 already forces a four. No extension hypothesis. -/
theorem sharp_radial :
    IsGreatest {r : ℕ | ∃ p : Ranking, Function.Injective p ∧ Radial p r ∧ WindowFree p r}
      39 := by
  refine ⟨⟨_, Radius.fromWord_inj _, Distortion.radial, Distortion.free⟩, ?_⟩
  rintro r ⟨p, hi, hr, hw⟩
  by_contra ht
  exact Distortion.impossible ⟨p, hi, fun a b ha hb => hw a b (by omega) (by omega),
    fun a b hb => hr a b (by omega)⟩

theorem affine_inj {p : Ranking} (hp : Function.Injective p) (a : ℤ)
    {d : ℤ} (hd : d ≠ 0) : Function.Injective (fun i : ℤ => p (a+d*i)) := by
  intro i j h
  exact mul_left_cancel₀ hd (add_left_cancel (hp h))

theorem affine_fourFree {p : Ranking} (hp : FourFree p) (a d : ℤ) :
    FourFree (fun i : ℤ => p (a+d*i)) := by
  intro x y hxy hyz hzw
  have h := hp (a+d*x) (a+d*y) hxy
  rw [show 2*(a+d*y)-(a+d*x) = a+d*(2*y-x) by ring,
      show 3*(a+d*y)-2*(a+d*x) = a+d*(3*y-2*x) by ring] at h
  exact h hyz hzw

/-- At every scale and center, the rank order on the 81-point arithmetic
window reverses some pair whose radii differ by a factor greater than three. -/
theorem radial_inversion {p : Ranking} (hi : Function.Injective p) (hf : FourFree p)
    (a : ℤ) {d : ℤ} (hd : d ≠ 0) :
    ∃ i j : ℤ, j.natAbs ≤ 40 ∧ 3*i.natAbs < j.natAbs ∧ p (a+d*j) < p (a+d*i) := by
  have hu := affine_inj hi a hd
  by_contra hn
  apply Distortion.impossible ⟨_, hu, fun i j _ _ => affine_fourFree hf a d i j, ?_⟩
  intro i j hj ht
  exact lt_of_le_of_ne (le_of_not_gt (fun h => hn ⟨i,j,hj,ht,h⟩)) (hu.ne (by omega))

/-- Taking the first value as center makes both radii nonzero, at every
positive scale. These are ranks in the original infinite enumeration. -/
theorem unavoidable_inversion (f : ℕ ≃ ℤ) (hf : ¬ HasMonotoneAP f 4)
    {d : ℤ} (hd : d ≠ 0) :
    ∃ i j : ℤ, 0 < i.natAbs ∧ j.natAbs ≤ 40 ∧ 3*i.natAbs < j.natAbs ∧
      f.symm (f 0+d*j) < f.symm (f 0+d*i) := by
  obtain ⟨i,j,hj,ht,h⟩ := radial_inversion f.symm.injective
    ((fourFree_iff f).mpr hf) (f 0) hd
  refine ⟨i, j, ?_, hj, ht, h⟩
  by_contra hn
  have : i = 0 := by omega
  simp [this] at h

end Erdos195

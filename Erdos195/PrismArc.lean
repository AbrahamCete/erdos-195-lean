import Erdos195.PrismModel

/-! # Projecting points that lie within one quarter turn of an integer -/

namespace Erdos195.Prism
open Mantissa

def Near (m z : ℤ) := ∃ k : ℤ, |z - 4*m*k| < m

theorem Near.neg {m z : ℤ} (h : Near m z) : Near m (-z) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨-k, by rwa [show -z-4*m*(-k) = -(z-4*m*k) by ring, abs_neg]⟩

theorem Near.shift {m z y t : ℤ} (h : Near m z) (he : y = z + 4*m*t) :
    Near m y := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k+t, by rwa [he, show z+4*m*t-4*m*(k+t) = z-4*m*k by ring]⟩

/-- Four strict quarter-errors cannot add up to a nonzero whole turn. -/
theorem straight {m x y z u v w : ℤ}
    (hx : |x - 4*m*u| < m) (hy : |y - 4*m*v| < m) (hz : |z - 4*m*w| < m)
    (he : z = 2*y-x) : w = 2*v-u := by
  have ht : 4*m*(w-2*v+u) = -(z-4*m*w)+2*(y-4*m*v)-(x-4*m*u) := by
    rw [he]; ring
  have hb : |4*m*(w-2*v+u)| < 4*m := by
    rw [ht]
    simp only [abs_lt] at *
    omega
  have heq := Int.eq_zero_of_abs_lt_dvd (dvd_mul_right (4*m) (w-2*v+u)) hb
  have hm : 4*m ≠ 0 := by have := abs_nonneg (4*m*(w-2*v+u)); omega
  have := (mul_eq_zero.mp heq).resolve_left hm
  omega

def angle (q : ℕ) (x : ℤ) := (q : ℤ) * (2*x+1)

theorem angle_old {q R U : ℕ} (h : q*R ≤ U) (hq : 0 < q)
    {x : ℤ} (hx : mag x < R) : |angle q x| < 2*(U : ℤ) := by
  have hu : (q : ℤ) * R ≤ U := by exact_mod_cast h
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  rw [mag_lt] at hx
  have he : (2*x+1) < 2*(R : ℤ) := by omega
  have hl : -2*(R : ℤ) < 2*x+1 := by omega
  have ha := Int.mul_lt_mul_of_pos_left he hq'
  have hb := Int.mul_lt_mul_of_pos_left hl hq'
  unfold angle
  rw [show (q:ℤ)*(2*R) = 2*(q*R:ℤ) by ring] at ha
  rw [show (q:ℤ)*(-2*R) = -(2*(q*R:ℤ)) by ring] at hb
  exact abs_lt.mpr ⟨by omega,by omega⟩

theorem angle_small {q U : ℕ} (hq : 0 < q) {x : ℤ} (hx : |angle q x| < 2*(U : ℤ)) :
    mag x < U := by
  unfold angle at hx
  rw [mag_lt]
  have hh := abs_lt.mp hx
  have h₁ : (1:ℤ) ≤ q := by omega
  by_cases hs : 0 ≤ 2*x+1
  · have := Int.mul_le_mul_of_nonneg_right h₁ hs
    omega
  have ht := Int.mul_le_mul_of_nonneg_right h₁ (show 0 ≤ -(2*x+1) by omega)
  rw [mul_neg] at ht
  rw [mul_neg] at ht
  omega

theorem chart_of_near {S : Set ℤ} {R U V q : ℕ}
    (hq : 0 < q) (hu : q*R ≤ U)
    (h : ∀ x ∈ S, R ≤ mag x → mag x < V → Near (2*U) (angle q x)) :
    Nonempty (Chart (fun w => w.Marked S) R U V) := by
  classical
  have ex (x : ℤ) : ∃ k : ℤ, (mag x < R → k = 0) ∧ (k = 0 → mag x < U) ∧
      (x ∈ S → mag x < V → |angle q x - 4*(2*U:ℤ)*k| < 2*(U:ℤ)) := by
    by_cases hr : mag x < R
    · exact ⟨0,fun _ => rfl,fun _ => angle_small hq (angle_old hu hq hr),fun _ _ => by simpa using angle_old hu hq hr⟩
    by_cases hx : x ∈ S ∧ mag x < V
    · obtain ⟨k,hk⟩ := h x hx.1 (not_lt.mp hr) hx.2
      exact ⟨k,fun g => (hr g).elim,fun he => angle_small hq (by simpa [he] using hk),fun _ _ => hk⟩
    exact ⟨1,fun g => (hr g).elim,fun he => by omega,fun g t => (hx ⟨g,t⟩).elim⟩
  choose v ho hf hv using ex
  refine ⟨v,ho,hf,?_⟩
  intro w hs hw
  have ha := hv _ hs.1 hw.1
  have hb := hv _ hs.2.1 hw.2.1
  have hc := hv _ hs.2.2.1 hw.2.2.1
  have hd := hv _ hs.2.2.2 hw.2.2.2
  have hc' := straight ha hb hc (by unfold angle; rw [w.third]; ring)
  have hd' := straight hb hc hd (by unfold angle; rw [w.third, w.fourth]; ring)
  exact ⟨hc', by omega⟩

end Erdos195.Prism

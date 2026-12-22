import Erdos195.ReefTurn
import Erdos195.ReefTail

/-! # Exact columns inside any affine copy of the integers -/

namespace Erdos195.Reef
open Tide

/-- All three times are at least T. The signed factor z records
which of the rays contains the three sites. -/
def Hit (p : Ranking) (N : ℕ) (r d z : ℤ) (T j : ℕ) (y : ℤ) :=
  let x := r+d*y
  let t := d*(z*2^j)
  0 < x*z ∧ 2^(N-1)*|t| ≤ |x| ∧ T ≤ p (x+2*t) ∧ Desc p x t

variable {N k : ℕ} {a : Guide N} {p : Ranking} {r d y z : ℤ}

theorem normalize {B : ℕ} {t : ℤ} (hn : 2 ≤ N) (hd : 0 < d)
    (hy : 0 < y*z) (ht : 0 < t*z)
    (hw : 2*|r|+B+1 ≤ |y|) (hu : 2^N*|t| ≤ |y|) :
    0 < (r+d*y)*z ∧ 2^(N-1)*|d*t| ≤ |r+d*y| ∧ B ≤ (r+d*y+2*(d*t)).natAbs := by
  have ha := le_mul_of_one_le_left (abs_nonneg y) (show 1 ≤ d from hd)
  have hc : 2*(2^(N-1)*|d*t|) ≤ d*|y| := by
    rw [abs_mul,abs_of_pos hd]
    have := mul_le_mul_of_nonneg_left hu hd.le
    rw [show (2:ℤ)^N=2*2^(N-1) by rw [←pow_succ',show N-1+1=N by omega]] at this
    linarith
  rw [abs_eq_max_neg] at hw
  rcases mul_pos_iff.mp hy with ⟨hl,hh⟩|⟨hl,hh⟩
  · rw [abs_of_pos hl] at ha hw hc
    have := mul_pos hd (pos_of_mul_pos_left ht hh.le)
    have hx : 0 < r+d*y := by omega
    rw [abs_of_pos hx]
    exact ⟨mul_pos hx hh,by omega,by omega⟩
  rw [abs_of_neg hl,mul_neg] at ha hc
  rw [abs_of_neg hl] at hw
  have := mul_neg_of_pos_of_neg hd (neg_of_mul_pos_left ht hh.le)
  have hx : r+d*y < 0 := by omega
  rw [abs_of_neg hx]
  exact ⟨mul_pos_of_neg_of_neg hx hh,by omega,by omega⟩

/-- Restart at an arbitrary prefix, paying only the additional credit.
Neither the cut nor the size of the starting representative matters. -/
theorem restart (a : Guide N) (hp : Function.Injective p) (h4 : FourFree p)
    (r d : ℤ) (hd : 0 < d) (hk : N ∣ k) (u : ℤ) (T : ℕ) :
    ∃ (j : ℕ) (y z : ℤ), k ≤ j ∧ (2:ℤ)^k ∣ y-u ∧ |z| ≤ alphabet N ∧ z%2=1 ∧
      a.cost j y ≤ a.cost k u + credit N ∧ Hit p N r d z T j y := by
  let c := r+d*u
  let f := d*2^k
  have hf : 0 < f := by unfold f;positivity
  obtain ⟨B,hB⟩ := radius hp T
  obtain ⟨i,x,z,hz,ho,hc,hw,hy,hu,hr⟩ := turn (a.tail hk u)
    (affine_inj hp c hf.ne') (affine_fourFree h4 c f)
    (show 0 ≤ 2*|c|+B+1 by positivity)
  have ht : 0 < z*2^i*z := by
    rw [mul_right_comm];exact mul_pos (mul_self_pos.mpr (right_ne_zero_of_mul hy.ne')) (by positivity)
  obtain ⟨hs,hx,hb⟩ := normalize a.size hf hy ht hw hu
  refine ⟨k+i,2^k*x+u,z,by omega,⟨x,by ring⟩,hz,ho,?_,?_⟩
  · change a.cost (k+i) (2^k*x+u)-a.cost k u ≤ credit N at hc
    omega
  unfold Hit
  rw [show r+d*(2^k*x+u)=c+f*x by unfold c f;ring,
    show d*(z*2^(k+i))=f*(z*2^i) by unfold f;rw [pow_add];ring]
  exact ⟨hs,hx,hB _ hb,by unfold Desc at hr ⊢;ring_nf at hr ⊢;exact hr⟩

end Erdos195.Reef

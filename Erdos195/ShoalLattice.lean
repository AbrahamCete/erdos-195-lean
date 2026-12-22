import Erdos195.ShoalOdd

/-! # Many starts with a single common step in any chosen lattice -/

namespace Erdos195.Shoal
open Tide

/-- Count columns of the original lattice r+dℤ, i.e. count relative
coordinates modulo 2^j, not absolute coordinates in ℤ modulo 2^j. -/
def wakes (p : Ranking) (V : ℕ → ℕ) (r d z : ℤ) (L N : ℕ) : Pattern := fun j y =>
  let x := r+d*y
  let t := d*(z*2^j)
  0 < x*z ∧ (L:ℤ)*V j*|t| ≤ |x| ∧ N ≤ p (x+2*t) ∧ Desc p x t

def Fleet (p : Ranking) (Γ V : ℕ → ℕ) (r d z : ℤ) :=
  ∀ L N : ℕ, Thick Γ (wakes p V r d z L N)

variable {J Q R b h : ℕ} {u V F Γ : ℕ → ℕ} {p : Ranking} {r d y z : ℤ}

theorem normalize_turn {M L : ℕ} (hg : Gentle V) (hd : 0 < d) {j : ℕ}
    (hy : 0 < y*z)
    (hc : (((L+r.natAbs+M+1:ℕ):ℤ)*V j)*|z*2^j| ≤ |y|) :
    0 < (r+d*y)*z ∧ (L:ℤ)*V j*|d*(z*2^j)| ≤ |r+d*y| ∧
      M ≤ (r+d*y+2*(d*(z*2^j))).natAbs := by
  let T := (V j:ℤ)*|z*2^j|
  have hz : z ≠ 0 := right_ne_zero_of_mul hy.ne'
  have ht : 1 ≤ T := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hg.1 j)
    (show 0 < |z*2^j| from abs_pos.mpr (mul_ne_zero hz (by positivity)))
  have hh : (L:ℤ)*T+|r|+M+1 ≤ |y| := by
    push_cast at hc
    unfold T at *
    linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ |r|+M+1)]
  have he : (L:ℤ)*V j*|d*(z*2^j)| + |r|+M+1 ≤ d*|y| := by
    rw [abs_mul,abs_of_pos hd]
    have hi := le_mul_of_one_le_left (by positivity : 0 ≤ |r|+(M:ℤ)+1) (show 1 ≤ d from hd)
    unfold T at hh
    linarith [mul_le_mul_of_nonneg_left hh hd.le]
  have hw : 0 ≤ (L:ℤ)*V j*|d*(z*2^j)| := by positivity
  rcases mul_pos_iff.mp hy with ⟨hl,hu⟩|⟨hl,hu⟩
  · rw [abs_of_pos hl] at he
    have hs := neg_le_abs r
    have hp : 0 < r+d*y := by omega
    have := mul_pos hd (show 0 < z*2^j by positivity)
    rw [abs_of_pos hp]
    exact ⟨mul_pos hp hu,by omega,by omega⟩
  rw [abs_of_neg hl,mul_neg] at he
  have hs := le_abs_self r
  have hp : r+d*y < 0 := by omega
  have := mul_neg_of_pos_of_neg hd (mul_neg_of_neg_of_pos hu (by positivity : 0 < (2:ℤ)^j))
  rw [abs_of_neg hp]
  exact ⟨mul_pos_of_neg_of_neg hp hu,by omega,by omega⟩

theorem Crowd.fleet (t : Crowd (fun y => p (r+d*y)) Γ V z)
    (hp : Function.Injective p) (hd : 0 < d) (hg : Gentle V) : Fleet p Γ V r d z := by
  intro L N
  obtain ⟨M,hM⟩ := radius hp N
  apply (t (L+r.natAbs+M+1)).mono
  rintro j y ⟨hy,hc,hw⟩
  obtain ⟨hs,hx,ht⟩ := normalize_turn (L := L) (r := r) (M := M) hg hd hy hc
  refine ⟨hs,hx,hM _ ht,?_⟩
  unfold Desc at *
  ring_nf at hw ⊢
  exact hw

theorem Mint.lattice (v : Mint J Q R b h u F Γ) (hs : Slow Γ J)
    (hp : Function.Injective p) (h4 : FourFree p) (r d : ℤ) (hd : 0 < d) :
    ∃ z : ℤ, |z| ≤ 2^h ∧ z%2 = 1 ∧ Fleet p Γ (aperture J F) r d z := by
  obtain ⟨z,hz,ho,ht⟩ := v.odd hs (affine_inj hp r hd.ne') (affine_fourFree h4 r d)
  exact ⟨z,hz,ho,ht.fleet hp hd v.road.gentle⟩

end Erdos195.Shoal

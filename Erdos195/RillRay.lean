import Erdos195.RillFixed

/-! # A common side for all exponents and all lattices at the anchor

The uniform bound in `fixed` allows the side to depend on K and d.
Here it is the other way round: the side is fixed, and we trade the
uniform alphabet for uniformity in d if the other side fails.
-/

namespace Erdos195.Rill
open Surge

variable {p : Ranking} {K H : ℕ} {r d e z C s X t : ℤ}

theorem Narrow.relax (h : Narrow K X t) (hk : 0 < K) (hh : H ≤ K)
    (hx : 1 ≤ X) : Narrow H X t := by
  apply le_of_pow_le_pow_left₀ hk.ne' (by positivity : 0 ≤ X^(H+1))
  have hv := pow_le_pow_left₀ (by rw [mul_comm,pow_mul];positivity : 0 ≤ t^(2*K))
    (show t^(2*K) ≤ X^(K+1) from h) H
  rw [←pow_mul,←pow_mul] at hv ⊢
  rw [show 2*H*K = 2*K*H by ring]
  exact hv.trans (pow_le_pow_right₀ hx (by nlinarith))

theorem Fires.factor (h : Fires p K r (d*e) z) (hk : 0 < K) (hh : H ≤ K)
    (he : 0 < e) (hz : 0 < s*z) :
    ∃ w : ℤ, |w| ≤ e*|z| ∧ w%2 = 1 ∧ 0 < s*w ∧ Fires p H r d w := by
  have hn := right_ne_zero_of_mul hz.ne'
  have ht : Inward.ThinStep (e*|z|) (e*z) :=
    ⟨0,e*z,by rw [abs_mul,abs_of_pos he],by simp⟩
  obtain ⟨w,hw,ho,i,hi⟩ := ht.odd (mul_ne_zero he.ne' hn)
  have hpos : 0 < s*w := by
    have := mul_pos he hz
    rw [mul_left_comm,hi,mul_left_comm] at this
    exact pos_of_mul_pos_right this (by positivity)
  refine ⟨w,hw,ho,hpos,?_⟩
  intro a ha J N L hL
  obtain ⟨j,k,x,v⟩ := h _ ha J N L hL
  have hu : d*2^(k+i)*w=d*e*2^k*z := by rw [pow_add,mul_assoc _ _ w,mul_assoc,←hi];ring
  have hx : 0 < x*w := by
    have := mul_pos he v.side
    rw [mul_left_comm,hi,mul_left_comm] at this
    exact pos_of_mul_pos_right this (by positivity)
  refine ⟨j,k+i,x,v.mesh,v.level.trans (by omega),?_,hx,?_,?_,?_⟩
  · exact (show d*2^J ∣ d*e*2^J from ⟨e,by ring⟩).trans v.base
  · rw [hu]
    have := left_ne_zero_of_mul hx.ne'
    exact v.cost.relax hk hh (by rw [abs_eq_max_neg];omega)
  · rw [hu];exact v.late
  · rw [hu];exact v.back

def AllAt (p : Ranking) (s r : ℤ) := ∀ K : ℕ, 0 < K → ∀ d : ℤ, 0 < d →
  ∃ z : ℤ, z%2 = 1 ∧ 0 < s*z ∧ Fires p K r d z

def UniformAt (p : Ranking) (s r : ℤ) := ∀ K : ℕ, 0 < K → ∃ C : ℤ, ∀ d : ℤ, 0 < d →
  ∃ z : ℤ, |z| ≤ C ∧ z%2 = 1 ∧ 0 < s*z ∧ Fires p K r d z

theorem absent (hp : Function.Injective p) (h4 : FourFree p) (hs : s ≠ 0)
    (h : ¬AllAt p s r) : UniformAt p (-s) r := by
  unfold AllAt at h
  push Not at h
  obtain ⟨H,hH,e,he,h⟩ := h
  intro K hk
  refine ⟨e*price (setup (max K H)).Z,fun d hd => ?_⟩
  have hi : 0 < max K H := by omega
  obtain ⟨z,hz,ho,f⟩ := fixed (setup _) hp h4 hi r (d*e) (mul_pos hd he)
  rcases lt_or_gt_of_ne (mul_ne_zero hs (show z ≠ 0 by omega)) with hneg|hpos
  · obtain ⟨w,hw,hodd,hdir,g⟩ :=
      f.factor (H := K) (s := -s) hi (le_max_left _ _) he (by rwa [neg_mul,neg_pos])
    exact ⟨w,hw.trans (mul_le_mul_of_nonneg_left hz he.le),hodd,hdir,g⟩
  · rw [mul_comm d e] at f
    obtain ⟨w,_,hw,hdir,g⟩ := f.factor (H := H) hi (le_max_right _ _) hd hpos
    exact (h w hw hdir g).elim

theorem ray (hp : Function.Injective p) (h4 : FourFree p) (r : ℤ) :
    AllAt p 1 r ∨ AllAt p (-1) r := by
  refine or_iff_not_imp_left.mpr fun h K hk d hd => ?_
  obtain ⟨_,f⟩ := absent hp h4 one_ne_zero h K hk
  obtain ⟨z,_,hw⟩ := f d hd
  exact ⟨z,hw⟩

end Erdos195.Rill

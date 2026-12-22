import Erdos195.RillRaw
import Erdos195.Spindle

/-! # A bounded odd alphabet in every prescribed arithmetic progression -/

namespace Erdos195.Rill
open Surge Tide

variable {p : Ranking} {K J N j i : ℕ} {a : ℕ → ℕ} {r d L x t C z : ℤ}

theorem Limited.form (h : Limited |t| C) (ht : 2^i ∣ t) (hn : t ≠ 0) :
    ∃ (z : ℤ) (k : ℕ), |z| ≤ C ∧ z%2 = 1 ∧ i ≤ k ∧ t=2^k*z := by
  have hh : Inward.ThinStep C t := by
    obtain ⟨z,j,hz,hc,he⟩ := h
    rcases lt_or_gt_of_ne hn with h|h
    · rw [abs_of_neg h] at he
      exact ⟨j,-z,by rwa [abs_neg,abs_of_pos hz],by rw [mul_neg,mul_comm,←he,neg_neg]⟩
    · rw [abs_of_pos h] at he
      exact ⟨j,z,by rwa [abs_of_pos hz],by rw [mul_comm,he]⟩
  obtain ⟨z,hz,ho,k,rfl⟩ := hh.odd hn
  refine ⟨z,k,hz,ho,?_,rfl⟩
  by_contra! h
  have he := (pow_dvd_pow _ (show k+1 ≤ i from h)).trans ht
  rw [pow_succ] at he
  have := Int.dvd_of_mul_dvd_mul_left (by positivity) he
  omega

/-- The base lies in the prescribed dyadic cylinder and the step uses
exactly the signed factor z. The price is indexed by j ≤ k, not k. -/
structure Hit (p : Ranking) (K : ℕ) (r d z : ℤ) (a : ℕ → ℕ) (J N : ℕ) (L : ℤ)
    (j k : ℕ) (x : ℤ) : Prop where
  mesh : J ≤ j
  level : j ≤ k
  base : d*2^J ∣ x-r
  side : 0 < x*z
  cost : Narrow K |x| (L*2^(a j)*|d*2^k*z|)
  late : N ≤ p (x+2*(d*2^k*z))
  back : Desc p x (d*2^k*z)

private theorem leave (hx : 0 < x*t) (B : ℕ) (hu : |r|+B < d) :
    0 < (r+d*x)*t ∧ |x| ≤ |r+d*x| ∧ B ≤ (r+d*x+2*(d*t)).natAbs := by
  have h := abs_nonneg r
  have hd : 0 < d := by omega
  have ha := le_abs_self r
  have hb := neg_le_abs r
  rcases mul_pos_iff.mp hx with ⟨hx,ht⟩|⟨hx,ht⟩
  · have := mul_nonneg (by omega : 0 ≤ d-1) (by omega : 0 ≤ x-1)
    have hv := mul_pos hd ht
    have hh : 0 < r+d*x := by nlinarith
    refine ⟨mul_pos hh ht,?_,?_⟩
    · rw [abs_of_pos hx,abs_of_pos hh];nlinarith
    · have h' : (B:ℤ) ≤ r+d*x+2*(d*t) := by nlinarith
      omega
  · have := mul_nonneg (by omega : 0 ≤ d-1) (by omega : 0 ≤ -x-1)
    have hv := mul_neg_of_pos_of_neg hd ht
    have hh : r+d*x < 0 := by nlinarith
    refine ⟨mul_pos_of_neg_of_neg hh ht,?_,?_⟩
    · rw [abs_of_neg hx,abs_of_neg hh];nlinarith
    · have h' : r+d*x+2*(d*t) ≤ -(B:ℤ) := by nlinarith
      omega

theorem lattice (s : Setup K) (hp : Function.Injective p) (h4 : FourFree p) (hk : 0 < K)
    (r d : ℤ) (hd : 0 < d) (ha : Cheap a) (J N : ℕ) (hL : 1 ≤ L) :
    ∃ (z : ℤ) (j k : ℕ) (x : ℤ), |z| ≤ price s.Z ∧ z%2 = 1 ∧ Hit p K r d z a J N L j k x := by
  obtain ⟨B,hB⟩ := radius hp N
  let m := J+r.natAbs+B
  let q := d*2^m
  have hq : 0 < q := by unfold q;positivity
  have hv : |r|+B < q := by
    have hi : (m:ℤ) < 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m))
    have hh := le_mul_of_one_le_left (by positivity : 0 ≤ (2:ℤ)^m) (show 1 ≤ d from hd)
    rw [Int.abs_eq_natAbs]
    unfold q m at *
    omega
  obtain ⟨i,x,t,ht,he,hc,hw,h⟩ := raw s (affine_inj hp r hq.ne') (affine_fourFree h4 r q)
    hk (Branch.cheap_shift ha m) (one_le_mul_of_one_le_of_one_le hL (show 1 ≤ q from hq))
  obtain ⟨z,k,hz,ho,hk',hz'⟩ := hc.form he (right_ne_zero_of_mul ht.ne')
  obtain ⟨ha',hx,hn⟩ := leave ht B hv
  have hg : d*2^(k+m)*z = q*t := by unfold q;rw [hz',pow_add];ring
  refine ⟨z,i+m,k+m,r+q*x,hz,ho,by unfold m;omega,by omega,
    (mul_dvd_mul_left d (pow_dvd_pow _ (show J ≤ m by unfold m;omega))).trans ?_,
    ?_,?_,?_,?_⟩
  · exact ⟨x,by unfold q;ring⟩
  · rw [hz',←mul_assoc,mul_right_comm] at ha'
    exact pos_of_mul_pos_left ha' (by positivity)
  · rw [hg,abs_mul,abs_of_pos hq]
    apply hw.weaken (by positivity) _ (abs_nonneg x) hx
    exact le_of_eq (by ring)
  · rw [hg]
    exact hB _ hn
  · rw [hg]
    unfold Desc at *
    simpa only [show r+q*(x+2*t)=r+q*x+2*(q*t) by ring,
      show r+q*(x+t)=r+q*x+q*t by ring] using h

end Erdos195.Rill

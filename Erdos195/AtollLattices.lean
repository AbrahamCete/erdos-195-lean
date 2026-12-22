import Erdos195.AtollHamming

/-! # The common path persists through every compatible dyadic refinement -/

namespace Erdos195.Atoll
open Reef

variable {p : Ranking} {Y : ℕ → ℤ} {r a b d e z : ℤ}

private theorem cp (hd : Odd d) (k : ℕ) : IsCoprime d ((2:ℤ)^k) := by
  obtain ⟨u,hu⟩ := hd
  exact IsCoprime.pow_right (show IsCoprime d (2:ℤ) from ⟨1,-u,by rw [hu];ring⟩)

/-- The changed lattice has exactly the same physical triple, not
just another path with a compatible set of digits. -/
theorem Occurs.down (h : Occurs p Y r d z) (hy : Path Y) (ho : Odd d)
    {k : ℕ} (ha : d ∣ a-r) (hk : (2:ℤ)^k ∣ a-Y k) : Occurs p Y a (d*2^k) z := by
  intro J T A
  obtain ⟨j,y,hj,hc,hw⟩ := h (J+k) T A
  have he : d ∣ r+d*y-a := by
    rw [show r+d*y-a=d*y-(a-r) by ring];exact dvd_sub (dvd_mul_right _ _) ha
  have hg : (2:ℤ)^k ∣ r+d*y-a := by
    rw [show r+d*y-a=(r+d*y-Y j)+(Y j-Y k)-(a-Y k) by ring]
    exact dvd_sub (dvd_add ((pow_dvd_pow _ (by omega)).trans hc) (hy k j (by omega))) hk
  obtain ⟨u,hu⟩ := (cp ho k).mul_dvd he hg
  have ht : a+d*2^k*u = r+d*y := by omega
  refine ⟨j-k,u,by omega,?_,?_⟩
  · rw [ht,show r+d*y-Y (j-k)=r+d*y-Y j+(Y j-Y (j-k)) by ring]
    exact dvd_add ((pow_dvd_pow _ (Nat.sub_le j k)).trans hc) (hy _ _ (Nat.sub_le j k))
  unfold Hit
  rw [ht,show d*2^k*(z*2^(j-k))=d*(z*2^j) by
    rw [show d*2^k*(z*2^(j-k))=d*(z*(2^k*2^(j-k))) by ring,←pow_add,Nat.add_sub_of_le (show k ≤ j by omega)]]
  exact hw

theorem Tracks.cylinder (h : Tracks p Y) (hy : Path Y) (r : ℤ) (hd : 0 < d) (ho : Odd d) :
    ∃ z, |z| ≤ colors ∧ z%2 = 1 ∧ ∀ (k : ℕ) (a : ℤ),
      d ∣ a-r → (2:ℤ)^k ∣ a-Y k → Occurs p Y a (d*2^k) z := by
  obtain ⟨z,hz,hz',hw⟩ := h r d hd ho
  exact ⟨z,hz,hz',fun _ _ ha hk => hw.down hy ho ha hk⟩

/-- Descend from a common refinement to either of its odd factors. -/
theorem Occurs.up (h : Occurs p Y a (d*e) z) (he : 0 < e) (hr : d ∣ a-r) :
    Occurs p Y r d (e*z) := by
  obtain ⟨u,hu⟩ := hr
  intro J T A
  obtain ⟨j,y,hj,hc,hw⟩ := h J T A
  have hh : r+d*(u+e*y)=a+d*e*y := by linear_combination -hu
  refine ⟨j,u+e*y,hj,by rwa [hh],?_⟩
  unfold Hit
  rw [hh,show d*(e*z*2^j)=d*e*(z*2^j) by ring]
  exact ⟨by rw [mul_left_comm];exact mul_pos he hw.1,hw.2⟩

/-- Either a positive factor occurs at every odd dilation of the
anchor, or one negative bound suffices for all of them. -/
theorem Tracks.orientation (h : Tracks p Y) (r : ℤ) :
    (∀ d, 0 < d → Odd d → ∃ z, 0 < z ∧ z%2=1 ∧ Occurs p Y r d z) ∨
    (∃ C : ℤ, ∀ e, 0 < e → Odd e → ∃ z, z < 0 ∧ |z| ≤ C ∧ z%2=1 ∧ Occurs p Y r e z) := by
  by_cases hh : ∀ d, 0 < d → Odd d → ∃ z, 0 < z ∧ z%2=1 ∧ Occurs p Y r d z
  · exact .inl hh
  push Not at hh
  obtain ⟨d,hd,ho,hw⟩ := hh
  refine .inr ⟨d*colors,fun e he hu => ?_⟩
  obtain ⟨z,hz,hz',hf⟩ := h r _ (mul_pos hd he) (ho.mul hu)
  have hn : z < 0 := by
    by_contra! h'
    exact hw _ (mul_pos he (by omega : 0 < z)) (Int.odd_iff.mp
      (hu.mul (Int.odd_iff.mpr hz'))) (hf.up he (by simp))
  rw [mul_comm d e] at hf
  exact ⟨d*z,mul_neg_of_pos_of_neg hd hn,by
    rw [abs_mul,abs_of_pos hd];exact mul_le_mul_of_nonneg_left hz hd.le,
    Int.odd_iff.mp (ho.mul (Int.odd_iff.mpr hz')),hf.up hd (by simp)⟩

end Erdos195.Atoll

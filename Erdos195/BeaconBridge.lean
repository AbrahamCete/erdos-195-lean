import Erdos195.BeaconRail

/-! # The next bit suffices for comparisons at arbitrary fixed ratios -/

namespace Erdos195.Beacon
open Chord

variable {p : Ranking} {x y H C T D : ℤ} {K n : ℕ}

private theorem bridge (hp : Function.Injective p) (hc : 0 < C) (k : ℕ)
    (hh : 5*(2:ℤ)^k ≤ H) (h : ∀ i : ℕ, i ≤ k → Tone p (2^i) T C)
    (n j : ℕ) (hj : 0 < j) (hn : j+n ≤ k)
    (hx : T+2*C*H ≤ x) (hy : T+2*C*H ≤ y) (ho : (y-x)%2=1)
    (hw : |y-x| ≤ (n+2)*H) (hf : Fast p 1 x)
    (he : Fast p (2^j) x ∨ ¬Fast p (2^j) y) : p x < p y := by
  have t : Tone p 1 T C := by simpa using h 0 (Nat.zero_le _)
  have hc' : 0 ≤ 2*C*H := mul_nonneg (by omega) ((show 0 ≤ 5*(2:ℤ)^k by positivity).trans hh)
  have finish (x y : ℤ) (hx : T+2*C*H ≤ x) (hy : T+2*C*H ≤ y)
      (ho : (y-x)%2=1) (hw : |y-x| ≤ 2*H) (hf : Fast p 1 x) : p x < p y := by
    have := mul_le_mul_of_nonneg_left hw hc.le
    rw [show C*(2*H)=2*C*H by ring] at this
    exact (t.chord x y (y-x) (by omega) (by omega) (by ring) ho).mpr hf
  induction n generalizing j x y with
  | zero => exact finish _ _ hx hy ho (by simpa using hw) hf
  | succ n ih =>
    by_cases small : |y-x| ≤ 2*H
    · exact finish _ _ hx hy ho small hf
    have hm : 5*(2:ℤ)^j ≤ H :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
        (show j ≤ k by omega)) (by decide : (0:ℤ) ≤ 5)).trans hh
    have he' : (2:ℤ)^j%2=0 := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      rw [pow_succ',Int.mul_emod_right]
    have h₁ := h j (by omega)
    have h₂ := h (j+1) (by omega)
    rw [pow_succ'] at h₂
    rw [Nat.cast_succ,show ((n:ℤ)+1+2)*H = (n+2)*H+H by ring] at hw
    rcases he with e|e
    · obtain ⟨u,w,hu,hu',hv,_⟩ := rail hp (by positivity) he' hm hc
        (lt_of_not_ge small) hx hy h₁ h₂
      have ht := (le_min hx hy).trans w.inside
      have wu := w.gain
      have hf' := (t.same (by omega : T ≤ x) (by omega : T ≤ u)
        (z := u-x) (by ring) hu).mpr hf
      apply (hv e).trans
      apply ih (j+1) (by omega) (by omega) ht hy (by omega) (by omega) hf'
      rw [pow_succ']
      exact .inl (hu'.mpr e)
    · rw [abs_sub_comm] at small
      obtain ⟨u,w,hu,hu',_,hv⟩ := rail hp (by positivity) he' hm hc
        (lt_of_not_ge small) hy hx h₁ h₂
      have ht := (le_min hy hx).trans w.inside
      have wu := w.gain
      rw [abs_sub_comm x u,abs_sub_comm x y] at wu
      apply lt_trans _ (hv e)
      apply ih (j+1) (by omega) (by omega) hx ht (by omega) (by omega) hf
      rw [pow_succ']
      exact .inr (mt hu'.mp e)

/-- A common relative margin, not a common threshold, for every
finite collection of dyadic meshes. -/
def Cadence (p : Ranking) : Prop := ∃ C : ℤ, 0 < C ∧
  ∀ k : ℕ, ∃ T : ℤ, ∀ i : ℕ, i ≤ k → Tone p (2^i) T C

theorem Budget.rhythm (h : Budget p K) : Cadence p := by
  let b := 64*(4*(K:ℤ)+1)
  exact ⟨b*b,by unfold b; positivity,h.cadence (b := b) le_rfl⟩

/-- A favourable digit at any fixed finer scale suffices to start the relay. -/
theorem Cadence.span (h : Cadence p) (hp : Function.Injective p)
    (j : ℕ) (hj : 0 < j) (D : ℤ) (hd : 1 ≤ D) :
    ∃ B : ℤ, 1 ≤ B ∧ ∀ x y, B ≤ x → B ≤ y → |y-x| ≤ D*min x y →
      (y-x)%2=1 → Fast p 1 x → (Fast p (2^j) x ∨ ¬Fast p (2^j) y) → p x < p y := by
  obtain ⟨C,hc,roll⟩ := h
  let n := (8*C*D).toNat
  have en : (n:ℤ) = 8*C*D := Int.toNat_of_nonneg (by positivity)
  obtain ⟨T,ht⟩ := roll (n+j)
  let R := 5*(2:ℤ)^(n+j)
  have hr : 1 ≤ R := by
    have : 0 < R := by unfold R; positivity
    omega
  let B := max (2*T) (R*(4*C))
  have hb : 1 ≤ B := le_trans (by nlinarith : 1 ≤ R*(4*C)) (le_max_right _ _)
  refine ⟨B,hb,?_⟩
  intro x y hx hy hg ho hf he
  let m := min x y
  let H := m/(4*C)
  have hm : B ≤ m := le_min hx hy
  have hu : H*(4*C) ≤ m := Int.ediv_mul_le _ (by omega)
  have hh : R ≤ H := (Int.le_ediv_iff_mul_le (by omega : 0 < 4*C)).mpr
    ((le_max_right _ _).trans hm)
  have he' : m < (H+1)*(4*C) :=
    (Int.ediv_lt_iff_lt_mul (by omega : 0 < 4*C)).mp (by unfold H; omega)
  have hm' : m ≤ 8*C*H := by nlinarith
  have gap : |y-x| ≤ ((n:ℤ)+2)*H := by
    apply hg.trans
    have h₀ := mul_le_mul_of_nonneg_left hm' (by omega : 0 ≤ D)
    change D*m ≤ _
    rw [en]
    linarith
  have a : 2*T ≤ m := (le_max_left _ _).trans hm
  have charge : T+2*C*H ≤ m := by linarith
  exact bridge hp hc (n+j) hh ht n j hj (by omega)
    (charge.trans (min_le_left x y)) (charge.trans (min_le_right x y)) ho gap hf he

theorem Cadence.long (h : Cadence p) (hp : Function.Injective p) (D : ℤ) (hd : 1 ≤ D) :
    ∃ B : ℤ, 1 ≤ B ∧ ∀ x y, B ≤ x → B ≤ y → |y-x| ≤ D*min x y →
      (y-x)%2=1 → Link p x y := by
  simpa only [pow_one, Link] using h.span hp 1 (by decide) D hd

/-- At any fixed distance ratio, it suffices that the fast endpoint be
fast within its own child, or the slow endpoint slow in its own child. -/
theorem Budget.long (h : Budget p K) (D : ℤ) (hd : 1 ≤ D) :
    ∃ B : ℤ, 1 ≤ B ∧ ∀ x y, B ≤ x → B ≤ y → |y-x| ≤ D*min x y →
      (y-x)%2=1 → Link p x y := by
  exact h.rhythm.long h.inj D hd

end Erdos195.Beacon

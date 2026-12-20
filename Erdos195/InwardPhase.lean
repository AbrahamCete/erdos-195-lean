import Erdos195.InwardAnchor

/-! # The eventual bit and the quantitative cost of activation -/

namespace Erdos195.Inward.View

variable {v : View 0} {T j x : ℤ}

private theorem settle (h : ∀ i : ℤ, 0 ≤ i → i < 2 → v.Marker T i) :
    ∃ j : ℤ, v.Phase j := by
  obtain ⟨b,hb,_⟩ := v.unbounded 0 1 (gain*T) (by decide)
  let j := if v.p b < v.p (b+1) then b%2 else 1-b%2
  have hj : 0 ≤ j ∧ j < 2 := by unfold j; split <;> omega
  have hh (n : ℕ) : v.p (b+n) < v.p (b+n+1) ↔ (b+(n:ℤ))%2 = j := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,add_zero]
      unfold j; split <;> omega
    | succ n ih =>
      let y := b+(n:ℤ)
      have hw : gain*T ≤ v.u y :=
        hb.trans (v.mono.monotone (by unfold y; omega))
      have ht := h 0 (by decide) (by decide)
      have ho : v.V ≤ v.u y ∧ v.d ≤ v.u y := by
        have := ht.level
        have := ht.mesh
        have := v.pos
        unfold gain at hw
        omega
      have hu := v.no_dip ho.1 ho.2
      have hn := (h (1-y%2) (by omega) (by omega)).block hw (by omega)
      have hc : ¬ (v.p y < v.p (y+1) ∧ v.p (y+1) < v.p (y+2)) := by
        simpa [Directional.Jump,R] using hn
      change v.p y < v.p (y+1) ↔ y%2 = j at ih
      rw [show b+((n+1:ℕ):ℤ) = y+1 by unfold y; omega,show y+1+1 = y+2 by omega]
      omega
  refine ⟨j,hj,v.u b,fun y hy => ?_⟩
  have hby := v.mono.le_iff_le.mp hy
  have he := hh (y-b).toNat
  rwa [show b+((y-b).toNat:ℤ) = y by omega] at he

theorem phase_exists (v : View 0) : ∃ j : ℤ, v.Phase j := by
  let n := v.p 0 + v.p 1 + 1
  obtain ⟨T,ht⟩ := v.fence n
  let B := v.V + v.d + T.natAbs
  have := v.pos
  have := v.step
  apply settle (T := B)
  intro j hj hj'
  have hn : v.p j < n := by
    unfold n
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> omega
  have ha := ht _ hn
  refine ⟨by unfold B; omega,by unfold B; omega,j,by omega,by unfold B; omega,
    by unfold B; omega,fun z _ hz => ?_⟩
  by_contra! hle
  have hh := ht z (hle.trans_lt hn)
  unfold B at hz
  omega

private theorem back (h : v.Marker T j) (hj : 0 ≤ j ∧ j < 2)
    (hx : gain*T ≤ v.u x)
    (he : v.p (x+1) < v.p (x+2) ↔ (x+1)%2 = j) :
    v.p x < v.p (x+1) ↔ x%2 = j := by
  have hu : v.V ≤ v.u x ∧ v.d ≤ v.u x := by
    have := h.level
    have := h.mesh
    have := v.pos
    unfold gain at hx
    omega
  have hl := v.no_dip hu.1 hu.2
  by_cases ha : x%2 = j
  · omega
  have hn : ¬(v.p x < v.p (x+1) ∧ v.p (x+1) < v.p (x+2)) := by
    simpa [Directional.Jump,R] using h.block hx ha
  omega

theorem Phase.activate (hj : v.Phase j) (h : v.Marker T j) :
    v.Sign (gain*T) j := by
  obtain ⟨U,hu⟩ := hj.sign
  have hh (n : ℕ) (x : ℤ) (hx : gain*T ≤ v.u x) (hb : U ≤ v.u (x+n)) :
      v.p x < v.p (x+1) ↔ x%2 = j := by
    induction n generalizing x with
    | zero => exact hu _ (by simpa using hb)
    | succ n ih =>
      apply back h hj.bit hx
      rw [show x+2 = x+1+1 by omega]
      exact ih (x+1) (hx.trans (v.mono.monotone (by omega)))
        (by rwa [show x+1+(n:ℤ) = x+((n+1:ℕ):ℤ) by omega])
  intro x hx
  obtain ⟨b,hb,_⟩ := v.unbounded x 1 (max U (v.u x)) (by decide)
  have he : x ≤ b := v.mono.le_iff_le.mp (by omega)
  apply hh (b-x).toNat x hx
  rw [show x+((b-x).toNat:ℤ) = b by omega]
  omega

end Erdos195.Inward.View

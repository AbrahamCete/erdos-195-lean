import Erdos195.ApertureMarkers
import Erdos195.InwardGrowth

/-!
# Uniform transfer at every resolution

Use centres which are slow in the parent and fast in the child.
The third negative point is then fast within its child as well,
and the fourth positive point is slow within its child. This makes
the two bridge inequalities work for *every* low representative.
-/

namespace Erdos195.Inward.View

variable {K n w : ℕ} {v : View K} {A T a b j k : ℤ}

private theorem slot_start (ha : a%2 = j) (hb : b%4 = 2*k+(1-j)) :
    (2*(-a)- -b)%4 = (-(1-j)+2*(1-k))%4 := by
  rw [show 2*(-a)- -b = -(1-j)+2*(1-k)+4*(b/4-a/2+k-j) by omega,
    Int.add_mul_emod_self_left]

theorem slow_bit (hb : b%4 = 2*k+(1-j)) (_hj : 0 ≤ j ∧ j < 2) : b%2 ≠ j := by
  rw [← Int.emod_emod_of_dvd b (show (2:ℤ) ∣ 4 by decide),hb,
    add_comm,Int.add_mul_emod_self_left]
  omega

theorem slot_transfer (u : Fare K A) (h : v.Low n T 3)
    (fund : v.Funds T 3) (hf : v.Floor n T)
    (hj : v.Phase j) (hk : (v.down (1-j)).Phase k)
    (ha : v.p a < n) (hu : v.V ≤ v.u a ∧ v.u a ≤ T) (he : a%2 = j)
    (hb : b%4 = 2*k+(1-j)) (hh : 16*(A*(A*T)) ≤ v.u b) :
    v.p (2*b-a) < v.p b := by
  obtain ⟨hl,hd⟩ := Low.scale h (by decide)
  have := v.pos
  have hm := u.bound hl
  have hn := mul_le_mul_of_nonneg_right u.1 (show 0 ≤ A*T by omega)
  have fund₀ : v.Funds T 2 := fund.weaken (by decide)
  have h₀ : v.Low n T 2 := Net.weaken h (by decide)
  have h₁ : (v.flip.down (-(1-j))).Phase (1-k) := by
    rw [← v.switch,neg_neg]
    exact hk.reverse
  have h₂ := slow_bit hb hj.bit
  have hp := early u h₀ fund₀ hf hj h₁ ha hu he h₂ (by omega) (Or.inl (slot_start he hb))
  have hg : v.Glow (8*(A*(A*T))) j (1-j) k :=
    ⟨active u h₀ fund₀ hf hj,active u (Low.child h _) (fund.child _) (hf.down _) hk,hk.bit,
      by omega,fun x hx => u.ready hl fund.pay (by omega)⟩
  have := v.third a b
  exact hg.echo he h₂ (by omega) (by omega) (by omega) hp (Or.inr (slot_end hj.bit he hb))

structure Charge (K w : ℕ) : Prop where
  scale : K+1 ≤ w
  large : (4:ℤ) ≤ 2^w
  pay : ∀ {v : View K} {n : ℕ} {T j k b : ℤ}, v.Low n T 3 → v.Funds T 3 → v.Floor n T →
    v.Phase j → (v.down (1-j)).Phase k → v.p b < n → b%4 = 2*k+(1-j) →
    2^w*T ≤ v.u b → v.Returns n T j b

theorem charge_exists (K : ℕ) : ∃ w, Charge K w := by
  obtain ⟨A,u⟩ := fare_exists K
  let C := 16*(A*A)
  let w := C.natAbs+K+1
  have h₀ : 4 ≤ C := by
    have := u.1
    have := le_mul_of_one_le_left (show 0 ≤ A by omega) (show 1 ≤ A by omega)
    unfold C; omega
  have hw : C ≤ (2:ℤ)^w := by
    have ht : (w:ℤ) < (2:ℤ)^w := by exact_mod_cast (Nat.lt_two_pow_self (n := w))
    exact (show C ≤ (w:ℤ) by unfold w; omega).trans ht.le
  refine ⟨w,by unfold w; omega,h₀.trans hw,?_⟩
  intro v n T j k b h fund hf hj hk hb he hh a ha hu he'
  have := v.pos
  have hm := mul_le_mul_of_nonneg_right hw (show 0 ≤ T by omega)
  rw [show C*T = 16*(A*(A*T)) by unfold C; ring] at hm
  exact (slot_transfer u h fund hf hj hk ha hu he' he (hm.trans hh)).trans hb

/-- At aperture five the specialized observer gives a much smaller cost
and does not even need a fast sub-bit. -/
theorem wide_charge : Charge 0 50 := by
  refine ⟨by decide,by decide,?_⟩
  intro v n T j k b h _ hf hj _ hb he hh
  exact return_slow h le_rfl hf hj hb (slow_bit he hj.bit) hh

end Erdos195.Inward.View

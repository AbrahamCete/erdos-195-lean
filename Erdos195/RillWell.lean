import Erdos195.RillSwitches
import Erdos195.FlareWindow

/-! # A bounded odd alphabet supplies every local dyadic test -/

namespace Erdos195.Rill
open Direction Flare Tide

def Limited (t C : ℤ) := ∃ z : ℤ, ∃ i : ℕ, 0 < z ∧ z ≤ C ∧ t=z*2^i

def price (Z : ℤ) := 10^6*Z*Z

/-- Neither the larger strides nor the buffer require any restriction
on non-dyadic factors greater than the fixed price. -/
structure Well (p : Ranking) (O Z M : ℤ) : Prop where
  inj : Function.Injective p
  free : FourFree p
  big : 10^6 ≤ Z
  size : 1 ≤ M
  clear : ∀ a t : ℤ, O-price Z*M ≤ a → 0 < t → t ≤ price Z*M →
    Limited t (price Z) → ¬ Desc p a t

variable {p : Ranking} {O Z M a b f H : ℤ}

theorem laneInj (h : Function.Injective p) (a : ℤ) (hf : 0 < f) :
    Function.Injective (lane p a f) :=
  fun _ _ he => mul_left_cancel₀ hf.ne' (add_left_cancel (h he))

theorem laneFree (h : FourFree p) (a f : ℤ) : FourFree (lane p a f) := by
  intro i j
  have hh := h (a+f*i) (a+f*j)
  rw [show 2*(a+f*j)-(a+f*i)=a+f*(2*j-i) by ring,
      show 3*(a+f*j)-2*(a+f*i)=a+f*(3*j-2*i) by ring] at hh
  exact hh

theorem Well.corridor (h : Well p O Z M)
    (hf : 0 < f) (hu : f ≤ Z*M) (ho : Limited f Z) (hl : O-Z*M ≤ a+f*b)
    (hh : 0 < H) (hw : H ≤ Z) :
    Corridor (Earlier (lane p a f)) b H := by
  have hi := laneInj h.inj a hf
  have line : Line (Earlier (lane p a f)) :=
    ⟨fun g => not_lt_of_gt g,fun g g' => lt_trans g g',
      fun g => lt_or_gt_of_ne (hi.ne g)⟩
  have hb := h.big
  have hz : 0 ≤ Z*M := by omega
  have hc : f*H ≤ Z*(Z*M) := by
    rw [mul_comm f];exact mul_le_mul hw hu hf.le (by omega)
  have hc' : Z*M ≤ Z*(Z*M) := le_mul_of_one_le_left hz (by omega)
  refine ⟨line,hh,?_⟩
  intro u hu'
  refine ⟨line,?_,?_⟩
  · intro i t hi' ht ht' h₁ h₂
    have low : O-price Z*M ≤ a+f*i := by
      have hh' := mul_le_mul_of_nonneg_left (show b ≤ i+56000*H by omega) hf.le
      unfold price
      linarith
    have st : f*t ≤ price Z*M := by
      have := mul_le_mul_of_nonneg_left (show t ≤ 56000*H by omega) hf.le
      unfold price
      linarith
    have he : Limited (f*t) (price Z) := by
      obtain ⟨z,k,hz,hz',eq⟩ := ho
      refine ⟨z*t,k,mul_pos hz ht,?_,by rw [eq];ring⟩
      have := mul_le_mul hz' (show t ≤ 56000*Z by omega) ht.le (by omega)
      unfold price; linarith [sq_nonneg Z]
    apply h.clear _ _ low (mul_pos hf ht) st he
    unfold Desc
    rw [show a+f*i+2*(f*t)=a+f*(i+2*t) by ring,
        show a+f*i+f*t=a+f*(i+t) by ring]
    exact ⟨h₁,h₂⟩
  intro i t _ ht _
  exact Guard.rising (p := lane p a f) (a := i) (fun u _ => laneFree h.free a f i u) ht

theorem Well.ground (h : Well p O Z M) (hh : 0 < H) (hw : H ≤ Z) :
    Corridor (Earlier p) O H := by
  have hm := h.size
  have hz : 1 ≤ Z*M := one_le_mul_of_one_le_of_one_le (by have := h.big;omega) hm
  have h₀ := h.corridor (a := 0) (b := O) (f := 1) (by decide) hz
    ⟨1,0,by decide,by omega,by simp⟩ (by omega) hh hw
  rwa [show lane p 0 1 = p by funext x;simp [lane]] at h₀

end Erdos195.Rill

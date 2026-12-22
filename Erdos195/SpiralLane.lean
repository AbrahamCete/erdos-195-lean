import Erdos195.SpiralBias

/-!
# Restrict the ordinary progression test and the cyclic action together
-/

namespace Erdos195.Spiral
open Finset ZMod Ripple
noncomputable section

def lane {m N : ℕ} (Q R : ℕ) (x : ZMod m) : ZMod N := ↑(Q*x.val+R)

variable {m N D Q R c : ℕ} {p : ZMod N → ℕ}

theorem lane_lt (e : N = Q*m) (r : R < Q) {i : ℕ} (l : i < m) :
    Q*i+R < N :=
  lt_of_lt_of_le (Nat.add_lt_add_left r _) (by
    rw [e,← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ l)

theorem lane_inj [NeZero m] (e : N = Q*m) (r : R < Q) :
    Function.Injective (lane (m := m) (N := N) Q R) := by
  intro x y he
  have E := congrArg ZMod.val he
  rw [lane,lane,val_natCast_of_lt (lane_lt e r x.val_lt),
    val_natCast_of_lt (lane_lt e r y.val_lt)] at E
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (by omega : 0 < Q)
    (Nat.add_right_cancel E))

theorem lane_safe (e : N = Q*m) (r : R < Q) (h : Safe p) :
    Safe (p ∘ (lane (m := m) Q R)) := by
  intro x d hx hd b
  have q : 0 < Q := by omega
  have l := lane_lt e r b
  have H := h (Q*x+R) (Q*d) (by nlinarith) (Nat.mul_pos q hd) (by nlinarith)
  simp only [Function.comp_apply,lane]
  rw [val_natCast_of_lt (show x < m by omega), val_natCast_of_lt (show x+d < m by omega),
    val_natCast_of_lt (show x+2*d < m by omega), val_natCast_of_lt b]
  rw [show Q*(x+d)+R = Q*x+R+Q*d by ring,
      show Q*(x+2*d)+R = Q*x+R+2*(Q*d) by ring,
      show Q*(x+3*d)+R = Q*x+R+3*(Q*d) by ring]
  exact H

theorem lane_act [NeZero m] (e : N = Q*m) (f : D*R = R+Q*c) (x : ZMod m) :
    lane Q R (wheel D c x) = (D:ZMod N)*lane Q R x := by
  let y := D*x.val+c
  have a : (wheel D c x).val = y%m := by
    rw [← val_natCast m y]
    simp only [y,wheel,Nat.cast_add,Nat.cast_mul,natCast_zmod_val]
  have w : (↑(Q*(y%m)+R) : ZMod N) = ↑(Q*y+R) := by
    have H : Q*y+R = Q*(y%m)+R+N*(y/m) := by
      nth_rw 1 [← Nat.mod_add_div y m]
      rw [e]
      ring
    rw [H,Nat.cast_add _ (N*(y/m)),Nat.cast_mul N (y/m),natCast_self,zero_mul,add_zero]
  have t : Q*y+R = D*(Q*x.val+R) := by unfold y; nlinarith
  unfold lane
  rw [a,w,t,Nat.cast_mul]

theorem lane_charge [NeZero m] [NeZero N] (e : N = Q*m)
    (r : R < Q) (f : D*R = R+Q*c) :
    (debt (p ∘ (lane (m := m) Q R)) (wheel D c)).card ≤
      (debt p ((D:ZMod N)* ·)).card := by
  refine card_le_card_of_injOn (lane Q R) ?_ (lane_inj e r).injOn
  intro x hx
  have h := (mem_filter.mp hx).2
  simp only [Function.comp_apply,lane_act e f] at h
  exact mem_filter.mpr ⟨mem_univ _,h⟩

end
end Erdos195.Spiral

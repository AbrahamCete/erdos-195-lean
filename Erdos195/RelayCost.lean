import Erdos195.RelayBridge
import Erdos195.InwardView

/-!
# Paying for a whole relay with a finite set of multipliers

At the largest recursive mesh q one has q M² ≤ 4(y−x); the tests
there have width only O(q M). This is why the relative aperture
can be made arbitrarily small without growing the multiplier list
with the distance along the ray.
-/

namespace Erdos195.Inward

open Direction

def rate (K : ℕ) : ℤ := 1000000*((K:ℤ)+1)
def strip (K : ℕ) (J : ℤ) := (1+2*J)*(4*span K)
def fee (K : ℕ) (J : ℤ) := rate K * strip K J

theorem span_big (K : ℕ) : 256 * rate K ≤ span K := by
  have hh : (K:ℤ)+1 < 2^(Nat.log 2 (K+1)+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (K+1)
  unfold rate span
  rw [pow_add]
  rw [pow_succ] at hh
  norm_num
  omega

theorem span_upper (K : ℕ) : span K ≤ 536870912*((K:ℤ)+1) := by
  have hh : (2:ℤ)^Nat.log 2 (K+1) ≤ (K:ℤ)+1 := by
    exact_mod_cast Nat.pow_log_le_self 2 (show K+1 ≠ 0 by omega)
  unfold span
  rw [pow_add,show (2:ℤ)^29 = 536870912 by decide]
  gcongr

theorem span_min (K : ℕ) : 1000 ≤ span K := by
  have := span_big K
  unfold rate at *
  omega

/-- Only the positive half of the aperture hypothesis is used.
R can be the order of occurrence or its opposite. -/
structure Screen (R : RelationZ) (u : ℤ → ℤ) (d V : ℤ) (K : ℕ) (L : ℤ) : Prop
    extends Line R where
  step : 0 < d
  add : ∀ a b, u (a+b) = u a + d*b
  pos : 1 ≤ V
  rise : ∀ b t, V ≤ u b → 0 < t → R b (b+t) → R (b+t) (b+2*t) →
    R (b+2*t) (b+3*t) → False
  halt : ∀ b t, 0 < t → V ≤ u b →
    (K:ℤ)*(u (b+2*t)-u b)+u (b+2*t) ≤ 5*u b →
    ThinStep (width K L) t → R (b+2*t) (b+t) → R (b+t) b → False

namespace Screen

variable {R : RelationZ} {u : ℤ → ℤ} {d V L J H x y a q g f : ℤ} {K : ℕ}

theorem mono (s : Screen R u d V K L) : StrictMono u := by
  intro i j h
  have := s.add i (j-i)
  rw [show i+(j-i) = j by omega] at this
  have := mul_pos s.step (sub_pos.mpr h)
  omega

theorem stripe (s : Screen R u d V K L)
    (ht : 2*V ≤ u x) (ha : x ≤ a) (hh : 0 < H) (hq : 0 < q)
    (budget : rate K*(d*q)*H ≤ u x)
    (list : ∀ t : ℤ, 0 < t → t ≤ 112000*H → ThinStep (width K L) (q*t)) :
    Corridor (Relay.zoom R a q) 0 H := by
  have line := s.toLine.pull (s := fun i => a+q*i)
    (fun _ _ he => mul_left_cancel₀ hq.ne' (add_left_cancel he))
  refine ⟨line,hh,fun c hc => ⟨line,?_,?_⟩⟩
  · intro b t hb hp hu
    have hd := mul_pos s.step hq
    have hn := mul_pos hd hh
    have hk : 0 ≤ (K:ℤ)*(d*q*H) := mul_nonneg (by positivity) hn.le
    have hl := s.mono.monotone (show x+q*(-(56000*H)) ≤ a+q*b from
      add_le_add ha (mul_le_mul_of_nonneg_left (by omega) hq.le))
    rw [s.add,show d*(q*(-(56000*H))) = -56000*(d*q*H) by ring] at hl
    have hr := mul_le_mul_of_nonneg_left (show 2*t ≤ 112000*H by omega) hd.le
    rw [show d*q*(2*t) = 2*(d*(q*t)) by ring,
      show d*q*(112000*H) = 112000*(d*q*H) by ring] at hr
    have hw := mul_le_mul_of_nonneg_left hr (show 0 ≤ (K:ℤ) by positivity)
    rw [show (K:ℤ)*(112000*(d*q*H)) = 112000*((K:ℤ)*(d*q*H)) by ring] at hw
    rw [show rate K*(d*q)*H =
      1000000*((K:ℤ)*(d*q*H))+1000000*(d*q*H) by unfold rate; ring] at budget
    have arg := s.halt (a+q*b) (q*t) (mul_pos hq hp) (by omega) (by
      rw [s.add,add_sub_cancel_left,show d*(2*(q*t)) = 2*(d*(q*t)) by ring]
      omega) (list t hp (by omega))
    unfold Relay.zoom
    rw [show a+q*(b+2*t) = a+q*b+2*(q*t) by ring,
      show a+q*(b+t) = a+q*b+q*t by ring]
    exact arg
  · intro b t hb hp _
    have hv := s.pos
    have hl := s.mono.monotone (show x+q*(-(56000*H)) ≤ a+q*b from
      add_le_add ha (mul_le_mul_of_nonneg_left (by omega) hq.le))
    rw [s.add,show d*(q*(-(56000*H))) = -56000*(d*q*H) by ring] at hl
    have hs := le_mul_of_one_le_left (mul_pos (mul_pos s.step hq) hh).le
      (show 1 ≤ (K:ℤ)+1 by omega)
    rw [show rate K*(d*q)*H = 1000000*(((K:ℤ)+1)*(d*q*H)) by unfold rate; ring] at budget
    unfold Relay.zoom
    rw [show a+q*(b+3*t) = a+q*b+3*(q*t) by ring,
      show a+q*(b+2*t) = a+q*b+2*(q*t) by ring,
      show a+q*(b+t) = a+q*b+q*t by ring]
    exact s.rise (a+q*b) (q*t) (by omega) (mul_pos hq hp)

theorem width_ok (K : ℕ) (hl : J ≤ L) :
    112000*strip K J ≤ width K L := by
  have h := span_min K
  unfold strip width
  rw [← mul_assoc,mul_comm (112000:ℤ)]
  exact mul_le_mul_of_nonneg_right (by omega) (by omega)

theorem ground (s : Screen R u d V K L) (ht : 2*V ≤ u x) (hJ : 0 ≤ J) (hl : J ≤ L)
    (hc : fee K J * d ≤ u x) : Corridor R x (strip K J) := by
  have h := span_min K
  have hh : 0 < strip K J := mul_pos (by omega) (by omega)
  have ws := s.stripe ht le_rfl hh (by decide : (0:ℤ) < 1)
    (by rwa [show rate K*(d*1)*strip K J = fee K J*d by unfold fee; ring])
    (fun t hp hu => ⟨0,t,by rw [abs_of_pos hp]; exact hu.trans (width_ok K hl),by simp⟩)
  refine ⟨s.toLine,hh,fun b hb => ?_⟩
  have wu := (ws.patch (b-x) (by omega)).affine (-x) (by decide : (0:ℤ)<1)
    (A := b-56000*strip K J) (B := b+56000*strip K J) (by omega) (by omega)
  simpa [Relay.zoom,← add_assoc] using wu

end Screen
end Erdos195.Inward

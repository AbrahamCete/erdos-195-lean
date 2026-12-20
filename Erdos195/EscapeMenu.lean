import Erdos195.EscapeRoll
import Erdos195.Spindle

/-! # Activating all fixed grids by excluding one short list of odd factors -/

namespace Erdos195.Escape

open Direction Inward

variable {p : Ranking} {V : ℤ} {K : ℕ}

def Stalled (p : Ranking) (V : ℤ) (K : ℕ) :=
  ∀ x t : ℤ, V ≤ x → 0 < t → (K:ℤ)*(2*t)+(x+2*t) ≤ 5*x →
    ThinStep (width K 16) t → p (x+2*t) < p (x+t) → p (x+t) < p x → False

private theorem screened (hp : Function.Injective p) (h : Up p)
    (hv : 1 ≤ V) (hs : Stalled p V K) (k : ℕ) (r : ℤ) :
    Screen (R (zoom p k r)) (fun x => 2^k*x+r) (2^k) V K 16 := by
  have hd : (0:ℤ) < 2^k := by positivity
  refine ⟨line (zoom_inj hp _ _),hd,fun _ _ => by ring,hv,?_,?_⟩
  · intro b t hb ht
    simp only [R,zoom]
    rw [show (2:ℤ)^k*(b+3*t)+r = 2^k*b+r+3*(2^k*t) by ring,
        show (2:ℤ)^k*(b+2*t)+r = 2^k*b+r+2*(2^k*t) by ring,
        show (2:ℤ)^k*(b+t)+r = 2^k*b+r+2^k*t by ring]
    exact h _ _ (by omega) (mul_pos hd ht)
  · intro b t ht hb hw he
    rw [show (2:ℤ)^k*(b+2*t)+r = 2^k*b+r+2*(2^k*t) by ring,add_sub_cancel_left] at hw
    simp only [R,zoom]
    rw [show (2:ℤ)^k*(b+2*t)+r = 2^k*b+r+2*(2^k*t) by ring,
        show (2:ℤ)^k*(b+t)+r = 2^k*b+r+2^k*t by ring]
    obtain ⟨i,z,hz,he⟩ := he
    exact hs _ _ hb (mul_pos hd ht) hw ⟨k+i,z,hz,by rw [pow_add,he,mul_assoc]⟩

theorem Stalled.gate (hs : Stalled p V K) (hp : Function.Injective p) (h : Up p)
    (hv : 1 ≤ V) (k : ℕ) (r : ℤ) :
    ∀ x : ℤ, max 1 (max (2*V-r) (max (-2*r) (fee K 16*2^k-r))) ≤ x →
      Gate (zoom p k r) x := by
  have s := screened hp h hv hs k r
  let d : ℤ := 2^k
  let u := fun x : ℤ => d*x+r
  have hd : 1 ≤ d := one_le_pow₀ (by decide : (1:ℤ) ≤ 2)
  intro x hx
  change max 1 (max (2*V-r) (max (-2*r) (fee K 16*d-r))) ≤ x at hx
  have hx' := le_mul_of_one_le_left (show 0 ≤ x by omega) hd
  have ht : 2*V ≤ u x := by unfold u; omega
  have hc : fee K 16*d ≤ u x := by unfold u; omega
  have ang (y : ℤ) (hy : y ≤ 3*x) : u y ≤ 16*u x := by
    have := mul_le_mul_of_nonneg_left hy (show 0 ≤ d by omega)
    rw [show d*(3*x) = 3*(d*x) by ring] at this
    unfold u; omega
  have w := s.ground ht (by decide : (0:ℤ) ≤ 16) le_rfl hc
  have hh := Screen.strip_big K (by decide : (0:ℤ) ≤ 16)
  refine ⟨⟨_,hh.1,w⟩,?_,?_⟩
  · intro y g hxy hu hm hg hq hb hi h₁
    exact Relay.arriving w (s.deck ht le_rfl hc hg hb (y := y) (ang y hu))
      (show span K = 2^(29+Nat.log 2 (K+1)) from rfl) (span_min K) hxy hm hg hq
      (by omega) hi h₁
  · intro y g hxy hu hm hg hq hb hi h₁
    exact Relay.leaving w (s.deck ht le_rfl hc hg hb (y := y) (ang y hu))
      (show span K = 2^(29+Nat.log 2 (K+1)) from rfl) (span_min K) hxy hm hg hq
      (by omega) hi h₁

theorem Stalled.road (hs : Stalled p V K) (hp : Function.Injective p) (h : Up p)
    (hv : 1 ≤ V) : Road p :=
  ⟨hp,h,fun k r => ⟨_,hs.gate hp h hv k r⟩⟩

theorem menu (K : ℕ) : width (4*K) 16 ≤ 2^55*((K:ℤ)+1) := by
  have hh := span_upper (4*K)
  unfold width
  push_cast at hh
  rw [show (2:ℤ)^55 = 36028797018963968 by decide]
  omega

end Erdos195.Escape

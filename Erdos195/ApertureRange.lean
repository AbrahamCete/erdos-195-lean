import Erdos195.BridgeEdge
import Erdos195.WindowCost
import Erdos195.RelayFees
import Erdos195.InwardReflect

/-!
# Windows just above the square-root scale

A very large but uniform cost converts a local no-fall assumption
into bridge inequalities across a factor of three. All constants
depend on the requested aperture, with the grid spacing appearing as a polynomial.
-/

namespace Erdos195.Inward.View

open Direction

variable {K : ℕ} {v : View K} {x y g J : ℤ}

private theorem patch (v : View K) {a H : ℤ} (hL : v.limit = 0) (ha : x ≤ a) (hh : 0 < H)
    (ht : 2*v.V ≤ v.u x)
    (he : 1000000*((K:ℤ)+1)*v.d*H ≤ v.u x)
    (hc : ∀ h w : ℤ, v.u x ≤ 2*h → 0 ≤ w →
      w ≤ 1000000*((K:ℤ)+1)*v.d*H → Cap K h w) :
    Window v.R (a-56000*H) (a+56000*H) := by
  refine ⟨v.line,?_,fun b t _ hp _ => v.rise b t hp⟩
  intro b t hb hp hu
  have hd := mul_pos v.step hh
  have hk : 0 ≤ (K:ℤ)*(v.d*H) := mul_nonneg (by positivity) hd.le
  have hl := v.mono.monotone (show x+ -(56000*H) ≤ b by omega)
  rw [v.add,show v.d* -(56000*H) = -56000*(v.d*H) by ring] at hl
  have hr := mul_le_mul_of_nonneg_left (show 2*t ≤ 112000*H by omega) v.step.le
  rw [show v.d*(112000*H) = 112000*(v.d*H) by ring] at hr
  have hw := mul_le_mul_of_nonneg_left hr (show 0 ≤ (K:ℤ) by positivity)
  rw [show (K:ℤ)*(112000*(v.d*H)) = 112000*((K:ℤ)*(v.d*H)) by ring] at hw
  rw [show 1000000*((K:ℤ)+1)*v.d*H =
    1000000*((K:ℤ)*(v.d*H)) + 1000000*(v.d*H) by ring] at he hc
  have ban := v.ban b t
  rw [hL] at ban
  refine ban (Or.inl ⟨hp,by omega,by rw [v.add,add_sub_cancel_left]; omega,?_⟩)
  rw [v.add,add_sub_cancel_left]
  exact hc _ _ (by omega) (mul_nonneg v.step.le (by omega)) (by omega)

/-- The two edge rules and the small windows needed to use them.
The proof of travel can use a single fine grid or a whole dyadic relay. -/
structure Room (v : View K) (x J : ℤ) : Prop where
  local_grid : ∃ H, 1000 ≤ H ∧ 2*J ≤ H ∧ Corridor v.R x H
  arriving : ∀ {y g}, x < y → v.u y ≤ 3*v.u x → x%2 ≠ y%2 →
    0 < g → g%2 = 0 → g ≤ J → v.p x < v.p (x+1) → v.p (y-g) < v.p y → v.p x < v.p y
  leaving : ∀ {y g}, x < y → v.u y ≤ 3*v.u x → x%2 ≠ y%2 →
    0 < g → g%2 = 0 → g ≤ J → v.p x < v.p (x+g) → v.p (y-1) < v.p y → v.p x < v.p y

theorem Room.unit (h : v.Room x J) : ∃ H, 1000 ≤ H ∧ Corridor v.R x H := by
  obtain ⟨H,hh,_,hw⟩ := h.local_grid
  exact ⟨H,hh,hw⟩

private theorem fine_cost (K : ℕ) (J : ℤ) (hj : 0 ≤ J) : ∃ A : ℤ, 1000 ≤ A ∧
    ∀ (v : View K) (x : ℤ), v.limit = 0 →
    2*v.V ≤ v.u x → A*v.d^(K+1) ≤ v.u x → v.Room x J := by
  let L : ℤ := max 1000 (2*J)
  have hl : 1000 ≤ L := le_max_left _ _
  have hL : 2*J ≤ L := le_max_right _ _
  obtain ⟨A,hA,h⟩ := window_cost K
    (by omega : 1000 ≤ 1000000*((K:ℤ)+1)) (by omega : 1 ≤ L)
  refine ⟨A,hA,fun w a hL' ht ha => ?_⟩
  obtain ⟨n,hn,he,hc⟩ := h w.d (w.u a) w.step ha
  have hh : 1000 ≤ L*2^n := hl.trans (le_mul_of_one_le_right
    (by omega) (one_le_pow₀ (by decide : (1:ℤ) ≤ 2)))
  have ht' := mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ (2:ℤ)^n)
  have ws : Corridor w.R a (L*2^n) :=
    ⟨w.line,by omega,fun b hb => w.patch hL' hb (by omega) ht he hc⟩
  have hd (b : ℤ) (hb : w.u b ≤ 3*w.u a) : b-a ≤ 2^n*2^n := by
    have h₁ := w.add a (b-a)
    rw [show a+(b-a) = b by omega] at h₁
    apply le_of_mul_le_mul_left _ w.step
    rw [← mul_assoc]
    omega
  have hv := le_mul_of_one_le_right (show 0 ≤ 2*J by omega)
    (one_le_pow₀ (by decide : (1:ℤ) ≤ 2) (n := n))
  refine ⟨⟨_,hh,hv.trans ht',ws⟩,?_,?_⟩
  · intro y g hxy hu hp hg he hb hi h₁
    exact ws.arriving le_rfl hxy (hd y hu) hp hg he
      ((mul_le_mul_of_nonneg_right (by omega) (by positivity)).trans ht') hi h₁
  · intro y g hxy hu hp hg he hb hi h₁
    exact ws.leaving le_rfl hxy (hd y hu) hp hg he
      ((mul_le_mul_of_nonneg_right (by omega) (by positivity)).trans ht') hi h₁

theorem screen (v : View K) (he : v.limit ≠ 0) : Screen v.R v.u v.d v.V K v.limit := by
  refine ⟨v.line,v.step,v.add,v.pos,fun a t _ => v.rise a t,?_⟩
  intro b t ht hh hw hs
  exact v.ban _ _ (Or.inl ⟨ht,hh,hw,by simpa only [Test,he,ite_false] using hs⟩)

private theorem sparse_room (v : View K) (he : v.limit ≠ 0)
    (hj : 0 ≤ J) (hl : J ≤ v.limit) (ht : 2*v.V ≤ v.u x)
    (hc : fee K J * v.d ≤ v.u x) : v.Room x J := by
  have s := v.screen he
  have w := s.ground ht hj hl hc
  have hh := Screen.strip_big K hj
  have hp := v.pos
  refine ⟨⟨_,hh.1,by omega,w⟩,?_,?_⟩
  · intro y g hxy hu hm hg hq hb hi h₁
    exact Relay.arriving w (s.deck ht hl hc hg hb (y := y) (by omega))
      (show span K = 2^(29+Nat.log 2 (K+1)) from rfl) (span_min K) hxy hm hg hq (by omega) hi h₁
  · intro y g hxy hu hm hg hq hb hi h₁
    exact Relay.leaving w (s.deck ht hl hc hg hb (y := y) (by omega))
      (show span K = 2^(29+Nat.log 2 (K+1)) from rfl) (span_min K) hxy hm hg hq (by omega) hi h₁

theorem room_cost (K : ℕ) (J : ℤ) (hj : 0 ≤ J) : ∃ A : ℤ, 1000 ≤ A ∧
    ∀ (v : View K) (x : ℤ), v.Allows J →
    2*v.V ≤ v.u x → A*v.d^(K+1) ≤ v.u x → v.Room x J := by
  obtain ⟨A,hA,ha⟩ := fine_cost K J hj
  let B := max A (fee K J)
  have h₁ : A ≤ B := le_max_left _ _
  have h₂ : fee K J ≤ B := le_max_right _ _
  refine ⟨B,hA.trans h₁,fun w a hl ht hc => ?_⟩
  have hd := w.step
  by_cases he : w.limit = 0
  · exact ha w a he ht ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans hc)
  exact sparse_room w he hj (hl.resolve_left he) ht
    ((mul_le_mul h₂ w.mesh hd.le (by omega)).trans hc)

end Erdos195.Inward.View

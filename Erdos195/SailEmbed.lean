import Erdos195.SailCost

/-! # Projecting a whole octave and all its marked cells into a cylinder -/

namespace Erdos195.Sail
open Chord Tide Surf Beacon Finset Erdos195.Span

def bank (p : Ranking) (m : ℕ) : Board := ⟨p,2^m,9*2^m⟩

def expand (k : ℕ) (r y : ℤ) := 2^k*y+r

variable {p : Ranking} {m i k b : ℕ} {x y r u : ℤ}

theorem expand_inj (k : ℕ) (r : ℤ) : Function.Injective (expand k r) := by
  intro x y he
  unfold expand at he
  exact mul_left_cancel₀ (by positivity : (2:ℤ)^k ≠ 0) (add_right_cancel he)

theorem expand_band (hr : r ∈ row (2^k)) (h : Band (2*2^m) (8*2^m) x) :
    Band (2^(k+m)) (9*2^(k+m)) (expand k r x) := by
  obtain ⟨hl,hu⟩ := mem_row.mp hr
  have he := mul_le_mul_of_nonneg_left h.1 (by positivity : (0:ℤ) ≤ 2^k)
  have he' := mul_le_mul_of_nonneg_left h.2 (by positivity : (0:ℤ) ≤ 2^k)
  have hm := le_mul_of_one_le_right (by positivity : (0:ℤ) ≤ 2^k)
    (one_le_pow₀ (by decide : (1:ℤ)≤2) (n := m))
  unfold Chord.Band expand
  rw [pow_add]
  constructor <;> linarith

theorem expand_turn (h : Turn (zoom p k r) (2^i) x) :
    Turn p (2^(k+i)) (expand k r x) := by
  simp only [Turn,Fast,zoom,expand] at h ⊢
  rw [show 2^k*(x+2^i)+r=2^k*x+r+2^(k+i) by ring,
    show 2^k*(x+2^i+2^i)+r=2^k*x+r+2^(k+i)+2^(k+i) by ring] at h
  exact h

theorem Crash.map (hr : r ∈ row (2^k)) (h : Crash (deck (zoom p k r) m) i x) :
    Crash (bank p (k+m)) (k+i) (expand k r x) := by
  obtain ⟨hx,z,hz,hb,hq⟩ := h
  refine ⟨expand_band hr hx,z,hz,?_,?_⟩
  · rw [show expand k r x+3*(2^(k+i)*z) = expand k r (x+3*(2^i*z)) by unfold expand;ring]
    exact expand_band hr hb
  simp only [Quad,Asc,deck,bank,zoom,expand] at hq ⊢
  rw [show 2^k*(x+2^i*z)+r=2^k*x+r+2^(k+i)*z by ring,
    show 2^k*(x+2*(2^i*z))+r=2^k*x+r+2*(2^(k+i)*z) by ring,
    show 2^k*(x+3*(2^i*z))+r=2^k*x+r+3*(2^(k+i)*z) by ring] at hq
  exact hq

theorem Event.map (hr : r ∈ row (2^k)) (h : Event (deck (zoom p k r) m) i x) :
    Event (bank p (k+m)) (k+i) (expand k r x) :=
  h.imp (fun ⟨hx,ht⟩ => ⟨expand_band hr hx,expand_turn ht⟩) (Crash.map hr)

theorem Signal.map (hr : r ∈ row (2^k)) (h : Signal (deck (zoom p k r) m) i b x) :
    Signal (bank p (k+m)) (k+i) b (expand k r x) := by
  rcases h with ⟨E,he,h⟩|h
  · left
    refine ⟨E.image (expand k r),by rwa [card_image_of_injective _ (expand_inj k r)],?_⟩
    rintro u hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    obtain ⟨hb,ht,hd⟩ := h y hy
    refine ⟨expand_band hr hb,expand_turn ht,?_⟩
    unfold expand
    rw [add_sub_add_right_eq_sub,←mul_sub,pow_add]
    exact mul_dvd_mul_left _ hd
  exact .inr (h.map hr)

end Erdos195.Sail

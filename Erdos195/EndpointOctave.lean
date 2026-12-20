import Erdos195.EndpointScale

/-!
# A dichotomy far along every oriented ray

Either there is already a unit miss with repeated gap at most five,
or a short even-step triple has all odd extensions on the same side.
-/

namespace Erdos195.Endpoint
open Chord

def Rich (p : Ranking) (m k : ℕ) :=
  ∃ (x h : ℤ) (j : ℕ), |h| = 2*(m:ℤ)*2^j ∧ |h| ≤ (m*price k:ℕ) ∧
    |h|+1 ≤ reach k ∧ Core (2^k) (21*m*2^k) (margin (reach k)) x ∧
    Core (2^k) (21*m*2^k) (margin (reach k)) (x+2*h) ∧
    p x < p (x+h) ∧ p (x+h) < p (x+2*h) ∧ Arms p x h (reach k)

variable {p : Ranking} {m k : ℕ}

theorem Rich.miss (h : Rich p m k) :
    Miss p (2^k) (21*m*2^k) (m*price k:ℕ) := by
  obtain ⟨x,t,j,he,ht,hb,hx,hc,ha,h₁,hf⟩ := h
  have hh : t%2 = 0 := by
    rw [abs_eq_max_neg, mul_assoc] at he
    omega
  exact (hf.miss hx hc ha h₁ hh hb).widen le_rfl le_rfl ht

private theorem scale_core (hm : 0 < m) (hg : 0 < reach k)
    {x : ℕ} (hl : 2^k ≤ x) (hu : x ≤ 10*2^k) :
    Core (2^k) (21*m*2^k) (margin (reach k)) (2*m*x) := by
  have h₀ := covered k hg
  have h₁ : (2:ℤ)^k ≤ x := by exact_mod_cast hl
  have h₂ : (x:ℤ) ≤ 10*2^k := by exact_mod_cast hu
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (2:ℤ)*m)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (2:ℤ)*m)
  rw [show (2:ℤ)*m*(10*2^k) = 20*(m*2^k:ℤ) by ring] at h₄
  have h₅ : (2:ℤ)^k ≤ m*2^k :=
    le_mul_of_one_le_left (by positivity) (by omega)
  rw [mul_assoc] at h₃
  unfold Core Band
  rw [show (21:ℤ)*m*2^k = 21*(m*2^k:ℤ) by ring]
  omega

theorem octave (hp : Function.Injective p) (h4 : FourFree p) (hm : 0 < m) (A : ℕ) :
    ∃ k : ℕ, A ≤ k ∧
      (Miss p (2^k) (21*m*2^k) 5 ∨ Rich p m k) := by
  obtain ⟨B,hB⟩ := plenty m
  have hd : (2:ℤ)*m ≠ 0 := by positivity
  obtain ⟨k,hk,x,j,hl,hu,hw,_,_,h⟩ := short_ray hp h4 0 hd (A+B) 0
  refine ⟨k,by omega,?_⟩
  have ht := hB k (by omega)
  have hg : 0 < reach k := by omega
  let a := (2:ℤ)*m*x
  let t := (2:ℤ)*m*2^j
  have hx : Core (2^k) (21*m*2^k) (margin (reach k)) a :=
    scale_core hm hg hl (by omega)
  have hc : Core (2^k) (21*m*2^k) (margin (reach k)) (a+2*t) := by
    rw [show a+2*t = (2:ℤ)*m*↑(x+2*2^j:ℕ) by unfold a t; push_cast; ring]
    exact scale_core hm hg (by omega) hu
  have hp' : 0 < t := by unfold t; positivity
  have hb : t ≤ (m*price k:ℕ) := by
    have hh := Nat.mul_le_mul_left m hw
    rw [show t = (m:ℤ)*(2*2^j) by unfold t;ring]
    unfold price
    exact_mod_cast hh
  simp only [zero_add,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [show (2:ℤ)*m*(x+2^j) = a+t by unfold a t; ring,
    show (2:ℤ)*m*(x+2*2^j) = a+2*t by unfold a t;ring] at h
  rcases h with h | h
  · rcases fan hp h4 hg hx hc with g|g
    · exact Or.inl g
    exact Or.inr ⟨a,t,j,abs_of_pos hp',by rw [abs_of_pos hp'];exact hb,
      by rw [abs_of_pos hp'];omega,hx,hc,h.1,h.2,g⟩
  have hz : a+2*t+2*(-t) = a := by omega
  have hh : a+2*t+-t = a+t := by omega
  have hi : Core (2^k) (21*m*2^k) (margin (reach k)) (a+2*t+2*(-t)) := hz.symm ▸ hx
  rcases fan hp h4 hg hc hi with g|g
  · exact Or.inl g
  exact Or.inr ⟨a+2*t,-t,j,by rw [abs_neg,abs_of_pos hp'],
    by rw [abs_neg,abs_of_pos hp']; exact hb, by rw [abs_neg,abs_of_pos hp'];omega,hc,hi,
    by rw [hh];exact h.1,by rw [hh,hz];exact h.2,g⟩

end Erdos195.Endpoint

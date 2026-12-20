import Erdos195.ShortPrice
import Erdos195.ShortWeights

/-!
# Polylogarithmic dyadic-step progressions on every ray

In any ranking either a monotone triple with pure dyadic step
occurs or a monotone four with small dyadic part of its step occurs.
The latter alternative bounds the dyadic part, not the whole step.
The bound for a triple is on its full width.
-/

namespace Erdos195

namespace Short

open Chord

variable {p : Ranking} {B : ℕ → ℝ}

/-- The two possible directions are alternatives, not simultaneous conclusions. -/
def Chain (u v w : ℕ) := (u < v ∧ v < w) ∨ (w < v ∧ v < u)

def Triple (p : Ranking) (k n : ℕ) (H : ℝ) :=
  ∃ x j : ℕ, 2^k ≤ x ∧ x+2*2^j ≤ 10*2^k ∧ (2:ℝ)*2^j ≤ H ∧
    n ≤ p x ∧ n ≤ p (↑(x+2*2^j)) ∧ Chain (p x) (p (↑(x+2^j))) (p (↑(x+2*2^j)))

def Quartet (p : Ranking) (k n : ℕ) (H : ℝ) :=
  ∃ (a t : ℤ) (j : ℕ) (z : ℤ), z%2 = 1 ∧ t = 2^j*z ∧ (2:ℝ)^j ≤ H ∧
    Band (2^k) (9*2^k) a ∧ Band (2^k) (9*2^k) (a+3*t) ∧ n ≤ p a ∧
    p a < p (a+t) ∧ p (a+t) < p (a+2*t) ∧ p (a+2*t) < p (a+3*t)

theorem no_quartet (h : FourFree p) (k n : ℕ) (H : ℝ) : ¬ Quartet p k n H := by
  rintro ⟨a,t,_,_,_,_,_,_,_,_,h₁,h₂,h₃⟩
  have hh := h a (a+t) h₁
  rw [show 2*(a+t)-a = a+2*t by omega,show 3*(a+t)-2*a = a+3*t by omega] at hh
  exact hh h₂ h₃

private theorem from_gap {k n W : ℕ} {H : ℝ} (h : ¬ Gap p (2^k) W)
    (late : ∀ x : ℤ, (↑(2^k : ℕ):ℤ) ≤ x → n ≤ p x)
    (cheap : ∀ i : ℕ, i < W → (i:ℝ) ≤ H) : Triple p k n H := by
  unfold Gap at h
  push Not at h
  obtain ⟨x,t,hx,ht,⟨j,rfl⟩,hu,hw,hh⟩ := h
  have ht' : (0:ℕ) < 2^j := by positivity
  have e : (↑(2^j:ℕ):ℤ) = 2^j := by norm_cast
  have h₀ : (x.toNat:ℤ) = x := by omega
  have h₁ : (↑(x.toNat+2^j : ℕ):ℤ) = x+2^j := by omega
  have h₂ : (↑(x.toNat+2*2^j : ℕ):ℤ) = x+2*2^j := by omega
  refine ⟨x.toNat,j,by omega,by omega,?_,?_,?_,?_⟩
  · exact_mod_cast cheap (2*2^j) (by omega)
  · rw [h₀]; exact late x hx
  · rw [h₂]; exact late _ (by omega)
  · rw [h₀,h₁,h₂]; exact hh

private theorem from_guard {k n W : ℕ} {H : ℝ}
    (h : ¬ Guard p (↑(2^k:ℕ)) (9*↑(2^k:ℕ)) W)
    (late : ∀ x : ℤ, (↑(2^k : ℕ):ℤ) ≤ x → n ≤ p x)
    (cheap : ∀ i : ℕ, i < W → (i:ℝ) ≤ H) : Quartet p k n H := by
  unfold Guard at h
  push Not at h
  obtain ⟨b,y,x,a,d,z,hb,_,_,ha,⟨j,rfl⟩,hw,hz,ey,eb,ea,h₁,h₂,h₃⟩ := h
  have hx : (↑(2^j:ℕ):ℤ) = 2^j := by norm_cast
  refine ⟨b,y-b,j,-z,by omega,by rw [mul_neg]; omega,?_,?_,?_,late b hb.1,?_⟩
  · exact_mod_cast cheap (2^j) (by omega)
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using hb
  · rw [show b+3*(y-b) = a by omega]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ha
  · rw [show b+(y-b) = y by omega,show b+2*(y-b) = x by omega,
        show b+3*(y-b) = a by omega]
    exact ⟨h₁,h₂,h₃.1⟩

/-- An unconditional alternative for arbitrary injective ranks. -/
theorem three_or_four (hp : Function.Injective p)
    (hB : ∀ i, 0 < B i) (hs : Summable (fun i => 1/B i)) (A n : ℕ) :
    ∃ k : ℕ, A ≤ k ∧ (Triple p k n ((k+1:ℝ)*B k) ∨ Quartet p k n ((k+1:ℝ)*B k)) := by
  obtain ⟨W,hw,ht,hg⟩ := discretize hB hs
  obtain ⟨M,hM⟩ := radius hp n
  by_contra hf
  apply divergent (k := A+M) (w := W) hp _ ht
  intro i hi
  have hl (x : ℤ) (hx : (↑(2^i : ℕ):ℤ) ≤ x) : n ≤ p x := by
    have := Nat.lt_two_pow_self (n := i)
    exact hM _ (by omega)
  refine ⟨(hw i).1,(hw i).2,?_,?_⟩
  · by_contra h
    exact hf ⟨i,by omega,Or.inl (from_gap h hl (hg i))⟩
  · by_contra h
    exact hf ⟨i,by omega,Or.inr (from_guard h hl (hg i))⟩

end Short

/-- On every oriented affine sublattice a four-free ranking has
arbitrarily late triples of pure power-of-two step in lattice units.
The bound is on the full width, not just the step. -/
theorem short_lattice {p : Ranking} (hp : Function.Injective p) (h : FourFree p)
    (r : ℤ) {d : ℤ} (hd : d ≠ 0) {B : ℕ → ℝ}
    (hB : ∀ i, 0 < B i) (hs : Summable (fun i => 1/B i)) (A n : ℕ) :
    ∃ k : ℕ, A ≤ k ∧ Short.Triple (fun i => p (r+d*i)) k n (((k:ℝ)+1) * B k) := by
  obtain ⟨k,hk,h₁|h₂⟩ := Short.three_or_four (affine_inj hp r hd) hB hs A n
  · exact ⟨k,hk,h₁⟩
  · exact (Short.no_quartet (affine_fourFree h r d) k n _ h₂).elim

/-- Explicit polylogarithmic upper bound in terms of the octave index.
The ray's orientation and lattice mesh are both arbitrary. -/
theorem short_ray {p : Ranking} (hp : Function.Injective p) (h : FourFree p)
    (r : ℤ) {d : ℤ} (hd : d ≠ 0) (A n : ℕ) :
    ∃ k : ℕ, A ≤ k ∧ ∃ x j : ℕ, 2^k ≤ x ∧ x+2*2^j ≤ 10*2^k ∧
      2*2^j ≤ (k+1)^2 * (Nat.log 2 (k+1)+1)^2 ∧
      n ≤ p (r+d*x) ∧ n ≤ p (r+d*↑(x+2*2^j)) ∧
      Short.Chain (p (r+d*x)) (p (r+d*↑(x+2^j))) (p (r+d*↑(x+2*2^j))) := by
  have hb (i : ℕ) : 0 < ((i:ℝ)+1) * ((Nat.log 2 (i+1) : ℝ)+1)^2 := by positivity
  obtain ⟨k,hk,x,j,hx,hu,hw,h₁,h₂,h₃⟩ := short_lattice hp h r hd hb Short.log_cost A n
  rw [← mul_assoc,← sq] at hw
  exact ⟨k,hk,x,j,hx,hu,by exact_mod_cast hw,h₁,h₂,h₃⟩

end Erdos195

import Erdos195.Tide
import Erdos195.OutwardNat

/-! # The single-ray law for rankings of the natural numbers -/

namespace Erdos195.Tide
open Finset Beacon Chord

def NaturalFree (p : ℕ → ℕ) := ∀ a d : ℕ, 0 < d →
  ¬ ((p a < p (a+d) ∧ p (a+d) < p (a+2*d) ∧ p (a+2*d) < p (a+3*d)) ∨
    (p (a+3*d) < p (a+2*d) ∧ p (a+2*d) < p (a+d) ∧ p (a+d) < p a))

def naturalStarts (p : ℕ → ℕ) (k d : ℕ) :=
  {x ∈ Icc (2^k) (9*2^k) | (p x < p (x+d) ∧ p (x+d) < p (x+2*d)) ∨
    (p (x+2*d) < p (x+d) ∧ p (x+d) < p x)}

def naturalCount (p : ℕ → ℕ) (k n : ℕ) := ∑ j ∈ range n, (naturalStarts p k (2^j)).card

variable {p : ℕ → ℕ} {q : Ranking}

theorem lift (hp : Function.Injective p) (h : NaturalFree p) :
    ∃ q : Ranking, Function.Injective q ∧ RayFree q ∧ ∀ i : ℕ, q i = 2*p i := by
  obtain ⟨q,hi,hb,he⟩ := Outward.extend hp (fun a d hd ha hb hc =>
    h a d hd (.inr ⟨ha,hb,hc⟩))
  refine ⟨q,hi,?_,he⟩
  intro a b ha hc h₁ h₂ h₃
  have hn : a ≠ b := by rintro rfl; omega
  by_cases he' : a < b
  · have hh := h a.toNat (b-a).toNat (by omega)
    have h₀ := he a.toNat
    have hu := he (a.toNat+(b-a).toNat)
    have hv := he (a.toNat+2*(b-a).toNat)
    have hw := he (a.toNat+3*(b-a).toNat)
    rw [Int.toNat_of_nonneg ha] at h₀
    rw [show (↑(a.toNat+(b-a).toNat):ℤ)=b by omega] at hu
    rw [show (↑(a.toNat+2*(b-a).toNat):ℤ)=2*b-a by omega] at hv
    rw [show (↑(a.toNat+3*(b-a).toNat):ℤ)=3*b-2*a by omega] at hw
    exact hh (.inl ⟨by omega,by omega,by omega⟩)
  · have ht := hb (3*b-2*a) (a-b) hc (by omega)
    rw [show 3*b-2*a+3*(a-b)=a by omega,
      show 3*b-2*a+2*(a-b)=b by omega,show 3*b-2*a+(a-b)=2*b-a by omega] at ht
    exact ht h₁ h₂ h₃

theorem natural_eq (hp : Function.Injective p) (he : ∀ i : ℕ, q i = 2*p i) (k n : ℕ) :
    naturalCount p k n = count q k n := by
  apply sum_congr rfl
  intro j _
  let w := octave q (2^k)
  have heq (x : ℕ) : x ∈ naturalStarts p k (2^j) ↔ (x:ℤ) ∈ w.starts (2^j) := by
    have hj := Nat.one_le_two_pow (n := j)
    have hx := hp.ne (by omega : x ≠ x+2^j)
    have hx' := hp.ne (by omega : x+2^j ≠ x+2*2^j)
    simp only [naturalStarts,mem_filter,mem_Icc,Board.mem,w,octave,Band,Turn,Fast]
    rw [show (x:ℤ)+2^j = ↑(x+2^j:ℕ) by push_cast; rfl,
      show (↑(x+2^j:ℕ):ℤ)+2^j = ↑(x+2*2^j:ℕ) by push_cast; ring,he,he,he]
    omega
  refine card_bij (fun i _ => (i:ℤ)) (fun i hi => (heq i).mp hi)
    (fun _ _ _ _ h => by omega) ?_
  intro x hx
  have hh := ((Board.mem _ _ _).mp hx).1.1
  have hz : 0 ≤ x := (Int.natCast_nonneg _).trans hh
  exact ⟨x.toNat,(heq _).mpr (by rwa [Int.toNat_of_nonneg hz]),Int.toNat_of_nonneg hz⟩

theorem natural (hp : Function.Injective p) (h : NaturalFree p) :
    ¬ Summable fun k : ℕ => (naturalCount p k (k-18+3):ℝ)/2^k := by
  obtain ⟨q,hi,hb,he⟩ := lift hp h
  simp only [natural_eq hp he]
  exact harmonic (K := 0) hi (fun k _ => hb.sealed k)

end Erdos195.Tide

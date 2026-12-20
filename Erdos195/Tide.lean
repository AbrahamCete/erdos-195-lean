import Erdos195.TidePack

/-!
# A harmonic obstruction supported on powers of two

A ranking with no monotone four on a single ray has a divergent
weighted count of dyadic turns there. There is also a simultaneous
short-step version, with a monochromatic disjoint packing at every
cutoff in the same arbitrarily late octave.
-/

namespace Erdos195.Tide
open Beacon

variable {p : Ranking} {g : ℕ → ℝ}

theorem harvest (hp : Function.Injective p) (h : RayFree p)
    (hg : Summable g) (A N : ℕ) :
    ∃ k ≥ A+18, ∀ r ≤ k-18,
      ∃ j < depth k r, ∃ E : Finset ℤ,
        (∀ x ∈ E, (2:ℤ)^k ≤ x ∧ x ≤ 9*2^k ∧
          N ≤ p x ∧ N ≤ p (x+2^j) ∧ N ≤ p (x+2*2^j)) ∧
        Mono p (2^j) E ∧ DisjointAt (2^j) E ∧
        1 + g k * 2^k < (1+2*(depth k r:ℝ)*E.card)*2^r := by
  obtain ⟨B,hB⟩ := radius hp N
  obtain ⟨k,hk,hall⟩ := simultaneous hp (K := 0) (fun k _ => h.sealed k) hg (A+B)
  refine ⟨k,by omega,fun r hr => ?_⟩
  obtain ⟨j,hj,E,he,hm,hd,hc⟩ := pack hp h k (by unfold depth; omega : 0 < depth k r)
  refine ⟨j,hj,E,?_,hm,hd,(hall r hr).trans_le ?_⟩
  · intro x hx
    have hk₀ : (k:ℤ) < 2^k := by exact_mod_cast Nat.lt_two_pow_self
    have hj₀ : 0 < (2:ℤ)^j := by positivity
    obtain ⟨hl,hu⟩ := he x hx
    refine ⟨hl,hu,hB _ ?_,hB _ ?_,hB _ ?_⟩ <;> omega
  · exact_mod_cast (Nat.mul_le_mul_right (2^r)
      (Nat.add_le_add_left hc 1))

theorem lattice (hp : Function.Injective p) (h : FourFree p) (z : ℤ)
    {d : ℤ} (hd : d ≠ 0) : Diverges (score (line p z d)) :=
  adaptive (K := 0) (line_inj hp hd z)
    (fun _ _ a b _ _ => line_free h z d a b)

theorem lattice_pack (hp : Function.Injective p) (h : FourFree p)
    (z : ℤ) {d : ℤ} (hd : d ≠ 0) (hg : Summable g) (A N : ℕ) :
    ∃ k ≥ A+18, ∃ j < k-15, ∃ E : Finset ℤ,
      (∀ x ∈ E, (2:ℤ)^k ≤ x ∧ x ≤ 9*2^k ∧
        N ≤ p (d*x+z) ∧ N ≤ p (d*(x+2^j)+z) ∧ N ≤ p (d*(x+2*2^j)+z)) ∧
      Mono (line p z d) (2^j) E ∧ DisjointAt (2^j) E ∧
      g k * 2^k < 2*((k-15:ℕ):ℝ)*E.card := by
  obtain ⟨k,hk,hall⟩ := harvest (line_inj hp hd z)
    (fun a b _ _ => line_free h z d a b) hg A N
  have hh := hall 0 (Nat.zero_le _)
  rw [depth_zero,show k-18+3=k-15 by omega] at hh
  obtain ⟨j,hj,E,he,hm,hd',hc⟩ := hh
  refine ⟨k,hk,j,hj,E,he,hm,hd',?_⟩
  simpa only [pow_zero,mul_one,add_lt_add_iff_left] using hc

end Erdos195.Tide

import Erdos195.FloodPack

/-!
# Large common dyadic divisors for disjoint outward triples

No restriction at all is made on rising fours. For an arbitrary
ranking, retaining the option of a descending four instead, the
pressure divergence is unconditional.
-/

namespace Erdos195.Flood

open Tide Beacon

noncomputable def load (p : Ranking) (k : ℕ) :=
  pressure (octave p (2^k)) (k-18)

variable {p : Ranking} {g : ℕ → ℝ}

theorem divergence (hp : Function.Injective p) : Diverges (load p) := by
  apply Diverges.strip (A := 1) (B := 1)
  apply rule.divergent (k := 18) hp (fun _ _ => hp)
  intro k hk
  exact ⟨k-18,0,0,by omega,by decide,by simp [load]⟩

theorem upper (p : Ranking) (k : ℕ) : load p k < 2^(k-18) := coarse _ _

theorem general (hp : Function.Injective p) (h₀ : ∀ k, 0 ≤ g k)
    (hg : Summable g) (A : ℕ) :
    ∃ k ≥ A+18, ∃ j < k-18, g k * 2^k < 4*2^j ∧
      ∃ (t : ℤ) (E : Finset ℤ), Tiles (octave p (2^k)) j t E ∧
        (g k)^2 * 2^k < 64*(E.card:ℝ) := by
  obtain ⟨k,hk,h⟩ := (divergence hp).growth hg (A+18)
  have hn := h₀ k
  have hp' : 0 < (load p k:ℝ) := (by positivity : 0 ≤ g k * 2^k).trans_lt h
  obtain ⟨j,hj,hv,t,E,ht,he⟩ := burst p (2^k) (k-18)
    (by exact_mod_cast hp' : 0 < load p k)
  refine ⟨k,hk,j,hj,h.trans ?_,t,E,ht,?_⟩
  · exact_mod_cast (show load p k < 4*2^j from hv)
  · have hh : (load p k:ℝ)^2 < 64*2^k*E.card := by
      exact_mod_cast (show (load p k)^2 < 64*2^k*E.card from he)
    have hsq := pow_le_pow_left₀ (by positivity) h.le 2
    apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ 2^k)
    convert hsq.trans_lt hh using 1 <;> ring

def Beam (p : Ranking) (k j : ℕ) (t : ℤ) (E : Finset ℤ) :=
  0 < t ∧ t%128 ≠ 0 ∧ Separated j E ∧
    ∀ x ∈ E, (2:ℤ)^k ≤ x ∧ x+2*(2^j*t) ≤ 9*2^k ∧ Asc p x (2^j*t)

theorem ray (hp : Function.Injective p) (h4 : Outward.Against p) (h₀ : ∀ k, 0 ≤ g k)
    (hg : Summable g) (A : ℕ) :
    ∃ k ≥ A+18, ∃ j < k-18, g k * 2^k < 4*2^j ∧
      ∃ (t : ℤ) (E : Finset ℤ), Beam p k j t E ∧ (g k)^2 * 2^k < 64*(E.card:ℝ) := by
  obtain ⟨k,hk,j,hj,hg',t,E,⟨ht,ht',hs,ha⟩,he⟩ := general hp h₀ hg A
  refine ⟨k,hk,j,hj,hg',t,E,⟨ht,ht',hs,?_⟩,he⟩
  intro x hx
  have hh := ha x hx
  simp only [Offence,octave,Nat.cast_pow,Nat.cast_ofNat] at hh
  refine ⟨hh.1,hh.2.resolve_right ?_⟩
  rintro ⟨_,h₁,h₂,h₃⟩
  exact h4 _ _ ((by positivity : (0:ℤ) ≤ 2^k).trans hh.1) (by positivity) h₁ h₂ h₃

theorem lattice (hp : Function.Injective p) (h4 : FourFree p) (z : ℤ)
    {d : ℤ} (hd : d ≠ 0) (h₀ : ∀ k, 0 ≤ g k) (hg : Summable g) (A : ℕ) :
    ∃ k ≥ A+18, ∃ j < k-18, g k * 2^k < 4*2^j ∧
      ∃ (t : ℤ) (E : Finset ℤ), Beam (line p z d) k j t E ∧
        (g k)^2 * 2^k < 64*(E.card:ℝ) := by
  refine ray (line_inj hp hd z) ?_ h₀ hg A
  intro a t _ _ ha hb hc
  have hh := line_free h4 z d (a+3*t) (a+2*t) ha
  rw [show 2*(a+2*t)-(a+3*t)=a+t by ring,
      show 3*(a+2*t)-2*(a+3*t)=a by ring] at hh
  exact hh hb hc

end Erdos195.Flood

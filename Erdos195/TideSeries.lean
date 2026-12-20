import Erdos195.TideOctave
import Erdos195.ShortWeights

/-!
# Taking the cheapest valid depth at each octave

The clock can have arbitrary gaps. What drives divergence is that a
fixed threshold eventually sees no old points, whereas every fixed
finite starting block can be made entirely old by raising the threshold.
-/

namespace Erdos195.Tide
open Outward

variable {ok : Board → Prop} {fee : Board → ℕ → ℕ} {p : Ranking}
  {F : ℕ → ℕ} {k X m r u C : ℕ}

private theorem bill {a b d x : ℝ} (hx : 0 < x)
    (h : 2*a ≤ b+824633720832*d) :
    a/(2*x) ≤ b/(4*x) + 206158430208*(d/x) := by
  field_simp
  linarith

theorem Rule.toll (D : Rule ok fee) (hw : ok (Tide.octave p X))
    (hr : r+1 ≤ 2^u) (h : X = 262144*2^(m+r))
    (hc : (1+fee (Tide.octave p X) (m+u))*2^r ≤ C) (T : ℕ) :
    density p T X ≤ density p T (2*X) + 206158430208*((C:ℝ)/X) := by
  have hp : 0 < X := by rw [h]; positivity
  have hh := D.octave hw T m r u hr h
  have hh' : 2*mass p T (2*X) (2*X) ≤ mass p T (4*X) (4*X) + 824633720832*C := by
    omega
  unfold density
  rw [show 2*(2*X) = 4*X by omega,Nat.cast_mul,Nat.cast_ofNat,
    show (2:ℝ)*(2*(X:ℝ)) = 4*X by ring]
  exact bill (by positivity) (by exact_mod_cast hh')

/-- One may use different numbers of measured and unmeasured layers
at every octave. The bound is uniform over all cuts of the clock. -/
theorem Rule.price (D : Rule ok fee)
    (hw : ∀ i ≥ k, ok (Tide.octave p (2^i)))
    (hc : ∀ i ≥ k, ∃ m r u : ℕ, i = 18+(m+r) ∧ r+1 ≤ 2^u ∧
      (1+fee (Tide.octave p (2^i)) (m+u))*2^r ≤ F i) :
    Price p k (fun i => 206158430208*((F i:ℝ)/2^i)) := by
  intro i hi T
  obtain ⟨m,r,u,he,hr,ht⟩ := hc i hi
  have hh : 2^i = 262144*2^(m+r) := by rw [he,pow_add]; rfl
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using D.toll (hw i hi) hr hh ht T

def Diverges (F : ℕ → ℕ) := ¬ Summable fun i : ℕ => (F i:ℝ)/2^i

theorem Rule.divergent (D : Rule ok fee) (hp : Function.Injective p)
    (hw : ∀ i ≥ k, ok (Tide.octave p (2^i)))
    (hc : ∀ i ≥ k, ∃ m r u : ℕ, i = 18+(m+r) ∧ r+1 ≤ 2^u ∧
      (1+fee (Tide.octave p (2^i)) (m+u))*2^r ≤ F i) : Diverges F := by
  intro hs
  exact Price.divergent hp (fun _ => by positivity) (D.price hw hc) (hs.mul_left _)

theorem Diverges.strip {B A : ℕ} (h : Diverges (fun i => A+B*F i)) : Diverges F := by
  intro hs
  have h₀ : Summable (fun i : ℕ => 1/(2:ℝ)^i) := by
    simpa only [one_div,inv_pow] using summable_geometric_two
  apply h
  convert (h₀.mul_left (A:ℝ)).add (hs.mul_left (B:ℝ)) using 1
  funext i
  push_cast
  ring

theorem Diverges.growth {g : ℕ → ℝ} (h : Diverges F) (hg : Summable g) (K : ℕ) :
    ∃ k ≥ K, g k * 2^k < F k := by
  by_contra! hbad
  apply h
  apply (summable_nat_add_iff K).mp
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ ((summable_nat_add_iff K).mpr hg)
  intro i
  exact (div_le_iff₀ (by positivity)).mpr (hbad _ (by omega))

end Erdos195.Tide

import Erdos195.CraneSigned

/-! # Simultaneous harmonic anchors with a near-linear modulus -/

namespace Erdos195.Crane
open Erdos195.Cable Finset

open Erdos195.RayMerge Erdos195.Bow

variable {p : Ranking} {d : ℤ}

variable {ι : Type}

theorem fleet (s : Finset ι) (p : ι → Ranking) (z d : ι → ℤ)
    (a : ∀ i ∈ s, Function.Injective (p i)) (h : ∀ i ∈ s, FourFree (p i))
    (w : ∀ i ∈ s, d i ≠ 0) (j : ℕ) :
    Frugal (3^j) (s.card*(2*(j+2))) (fun n =>
      ∀ i ∈ s, Full (p i) (z i+d i*n) (d i)) :=
  Frugal.fleet s _ fun i v => full (a i v) (h i v) _ (w i v) j

theorem simultaneous (s : Finset ι) (p : ι → Ranking) (z d : ι → ℤ)
    (a : ∀ i ∈ s, Function.Injective (p i)) (h : ∀ i ∈ s, FourFree (p i))
    (w : ∀ i ∈ s, d i ≠ 0) {j : ℕ} (size : s.card*(2*(j+2)) < 3^j) :
    ∃ r : ℤ, 0 ≤ r ∧ r < 3^j ∧ ∀ n : ℤ, ∀ i ∈ s,
      Full (p i) (z i+d i*(r+3^j*n)) (d i) := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using (fleet s p z d a h w j).pick size

/-- A common progression for the entire prescribed pattern, each anchor
retaining all four words, even with its own submesh. -/
theorem pattern (a : Function.Injective p) (h : FourFree p) (w : d ≠ 0)
    (s : Finset ℤ) {j : ℕ} (size : s.card*(2*(j+2)) < 3^j) :
    ∃ r : ℤ, 0 ≤ r ∧ r < 3^j ∧ ∀ n : ℤ, ∀ x ∈ s, Full p (x+d*(r+3^j*n)) d :=
  simultaneous s (fun _ => p) id (fun _ => d) (fun _ _ => a) (fun _ _ => h)
    (fun _ _ => w) size

end Erdos195.Crane

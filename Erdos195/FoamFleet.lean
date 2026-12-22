import Erdos195.FoamSquare

/-! # A common progression carrying arbitrary fourfold harmonic fans -/

namespace Erdos195.Foam
open Erdos195.Cable Erdos195.Crane Finset

open Erdos195.RayMerge Erdos195.Bow

variable {p : Ranking} {x z d : ℤ} {k g y : ℕ}

variable {ι : Type}

/-- An arbitrary finite list of independent clocks, origins and nonzero
meshes. All use the same coefficient progression. -/
theorem fleet (s : Finset ι) (p : ι → Ranking) (z d : ι → ℤ)
    (a : ∀ i ∈ s, Function.Injective (p i)) (h : ∀ i ∈ s, FourFree (p i))
    (w : ∀ i ∈ s, d i ≠ 0) {J K : ℕ}
    (l : s.card*2 < 2^(J+1)) (r : s.card*(2*(K+2)) < 3^(K+1)) :
    ∃ c : ℤ, ∀ n : ℤ, ∀ i ∈ s,
      Quad (p i) (z i+d i*(c+↑(2^(J+1)*3^(K+1) : ℕ)*n)) (d i)
        (2^J*3^(K+1)) (3^K*2^(J+1)) := by
  let L (n : ℤ) := ∀ i ∈ s, Paired (p i) (z i+d i*n) (d i) 1 (2^J)
  let R (n : ℤ) := ∀ i ∈ s, Paired (p i) (z i+d i*n) (d i) 2 (3^K)
  have f : Frugal (2^(J+1)) (s.card*2) L := Frugal.fleet s _ fun i v =>
    paired_peak (a i v) (h i v) _ (w i v) J
  have g : Frugal (3^(K+1)) (s.card*(2*(K+2))) R := Frugal.fleet s _ fun i v =>
    paired_valley (a i v) (h i v) _ (w i v) K
  obtain ⟨_,_,_,x⟩ := f.pick l
  obtain ⟨_,_,_,y⟩ := g.pick r
  obtain ⟨c,b⟩ := join ((by decide : Nat.Coprime 2 3).pow (J+1) (K+1)) x y
  refine ⟨c,fun n i t => ⟨?_,?_⟩⟩
  · exact lanes (by ring) c (fun j => ((b j).1 i t).expand _) n
  exact lanes (by ring) c (fun j => ((b j).2 i t).expand _) n

/-- A single progression of index 36 suffices on any chart. The
anchor stride is 36 for all four runs; the step strides are 18 and 12. -/
theorem square (a : Function.Injective p) (h : FourFree p) (z : ℤ) (w : d ≠ 0) :
    ∃ c : ℤ, ∀ n : ℤ, Quad p (z+d*(c+36*n)) d 18 12 := by
  obtain ⟨c,v⟩ := fleet (J := 1) (K := 1) ({0} : Finset ℕ) (fun _ => p) (fun _ => z)
    (fun _ => d) (fun _ _ => a) (fun _ _ => h) (fun _ _ => w) (by decide) (by decide)
  exact ⟨c,fun n => v n 0 (mem_singleton_self _)⟩

theorem permutation (f : ℕ ≃ ℤ) : HasMonotoneAP f 4 ∨ ∀ (z d : ℤ), d ≠ 0 →
    ∃ c : ℤ, ∀ n : ℤ, Quad f.symm (z+d*(c+36*n)) d 18 12 :=
  or_iff_not_imp_left.mpr fun h z _ w =>
    square f.symm.injective ((fourFree_iff f).mpr h) z w

end Erdos195.Foam

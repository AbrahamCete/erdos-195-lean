import Erdos195.JettyCanal

/-! # Recentring the online test at an arbitrary surviving word -/

namespace Erdos195.Jetty
open Erdos195.Span Reef Swell

/-- At each block boundary, all but 2048 of the next words can keep the
current cost. The exceptional set need not be the same at different nodes.
Multiplication by any odd number simply relabels the next words. -/
def Rich (a : Guide 40) :=
  ∀ (k : ℕ) (r z : ℤ), 40 ∣ k → Odd z →
    ∃ F : Bits, wt F ≤ 2048 ∧
      ∀ i ∈ row Q, i ∉ F → a.cost (k+40) (r+2^k*z*i) ≤ a.cost k r

variable {a : Guide 40} {k : ℕ} {r z : ℤ}

def shift (a : Guide 40) (hk : 40 ∣ k) (r : ℤ) (hz : Odd z) : Guide 40 where
  size := by decide
  cost i x := a.cost (k+i) (r+2^k*z*x) - a.cost k r
  zero x := by
    have hh : a.cost k (r+2^k*z*x) = a.cost k r := a.congr ⟨z*x,by ring⟩
    simp [hh]
  congr := by
    rintro i x y ⟨u,hu⟩
    have hc : a.cost (k+i) (r+2^k*z*x) = a.cost (k+i) (r+2^k*z*y) :=
      a.congr ⟨z*u,by rw [pow_add];linear_combination 2^k*z*hu⟩
    rw [hc]
  step := by
    intro i x
    rw [←add_assoc k i 1]
    have := a.step (k+i) (r+2^k*z*x)
    omega
  lift := by
    intro i x hi
    obtain ⟨t,ht⟩ := a.lift _ (r+2^k*z*x) (dvd_add hk hi)
    obtain ⟨b,c,hc⟩ := adjust hz 40 t
    have he : a.cost (k+(i+40)) (r+2^k*z*(x+2^(i+2)*b)) =
        a.cost (k+i+40) (r+2^k*z*x+2^(k+i+2)*t) := by
      rw [←add_assoc k i 40]
      apply a.congr
      refine ⟨4*c,?_⟩
      simp only [pow_add]
      linear_combination 4*2^k*2^i*hc
    exact ⟨b,by rw [he];omega⟩

theorem Rich.shifted (h : Rich a) (hk : 40 ∣ k) (r : ℤ) (hz : Odd z) :
    Rich (shift a hk r hz) := by
  intro i s u hi hu
  obtain ⟨F,hF,hc⟩ := h (k+i) (r+2^k*z*s) (z*u) (dvd_add hk hi) (hz.mul hu)
  refine ⟨F,hF,?_⟩
  intro x hx he
  have hh := hc x hx he
  simp only [shift]
  rw [←add_assoc k i 40,show r+2^k*z*(s+2^i*u*x) =
    r+2^k*z*s+2^(k+i)*(z*u)*x by rw [pow_add];ring]
  exact Nat.sub_le_sub_right hh _

theorem Rich.first (h : Rich a) :
    ∃ F : Bits, wt F ≤ 2048 ∧ ∀ i ∈ row Q, i ∉ F → a.cost 40 i = 0 := by
  obtain ⟨F,hF,hc⟩ := h 0 0 1 (dvd_zero _) odd_one
  exact ⟨F,hF,fun i hi hj => by simpa [a.zero] using hc i hi hj⟩

end Erdos195.Jetty

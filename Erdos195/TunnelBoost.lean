import Erdos195.FiniteCorridor

/-!
# Crossing to an interior launch site

The price here is absolute. It is intentionally not optimized. The
quadratic conveyor pays many times over for one passage across that price.
-/

namespace Erdos195.Direction.Tunnel

/-- 10^29, in coordinates at the current mesh. -/
def pad : ℤ := 100000000000000000000000000000

theorem large : 1000000 ≤ pad := by decide

variable {R : RelationZ} {L H y z i j : ℤ}

/-- An odd link of bounded (but many padding widths) length. -/
theorem first (w : Window R L H) (hl : L ≤ -pad) (hh : y+pad ≤ H)
    (hy : 0 < y) (hu : y ≤ 1000*pad) (hp : y%2 = 1)
    {g : ℤ} (hg : 0 < g) (he : g%2 = 0) (hb : g ≤ 12)
    (h₀ : R 0 1) (h₁ : R (y-g) y) : R 0 y := by
  let t : ℤ := 576460752303423488
  have ht : 28000000000*t ≤ pad := by decide
  obtain ⟨S,hs,hm⟩ := w.continue_right (show 0 < t by decide)
    (show L ≤ (0:ℤ)-56000*t by omega) hy.le (by omega)
  apply (hm 0 y hy.le le_rfl).mpr
  apply hs.arriving (g := g) (n := 54) le_rfl hy _ (by omega) hg he _
    ((hm 0 1 hy.le (by omega)).mp h₀) ((hm _ _ (by omega) le_rfl).mp h₁)
  · have hh' : 1000*pad ≤ (2:ℤ)^54*2^54 := by decide
    omega
  · have ht' : 2*12*(2:ℤ)^54 ≤ t := by decide
    exact (mul_le_mul_of_nonneg_right (by omega : 2*g ≤ 2*12) (by positivity)).trans ht'

private theorem nonminimal (w : Window R L H) (hl : L ≤ -pad) (hu : 6*pad ≤ H)
    (h₀ : R 0 1) (hi : 4*pad ≤ i) (hi' : i ≤ 5*pad) (he : i%2 = 1)
    (hd : i-j ≤ 12) (hd' : j-i ≤ 12) (hp : j%2 = 1) (hr : R j i) : R 0 i := by
  have h := large
  have hn : i ≠ j := by rintro rfl; exact w.asymm hr hr
  rcases lt_or_gt_of_ne hn with h₁|h₁
  · have hs := w.either (a := i-(j-i)) (by omega) (by omega : 0 < j-i) (by omega)
    rw [show i-(j-i)+(j-i) = i by omega,show i-(j-i)+2*(j-i) = j by omega] at hs
    exact first w hl (by omega) (by omega) (by omega) he
      (by omega : 0 < j-i) (by omega) hd' h₀ (hs.resolve_right (w.asymm hr))
  · exact first w hl (by omega) (by omega) (by omega) he
      (by omega : 0 < i-j) (by omega) hd h₀ (by rwa [show i-(i-j) = j by omega])

private theorem pair (w : Window R L H) (hl : L ≤ -pad) (hu : 6*pad ≤ H)
    (hz : 4*pad ≤ z) (hz' : z ≤ 4*pad+12) :
    ∃ i : ℤ, z ≤ i ∧ i ≤ z+4 ∧ i%4 = z%4 ∧ R i (i+4) := by
  have h := large
  rcases w.either (a := z) (by omega) (by decide : (0:ℤ) < 4) (by omega) with p|p
  · exact ⟨z,le_rfl,by omega,rfl,p⟩
  exact ⟨z+4,by omega,le_rfl,by omega,by rwa [show z+4+4 = z+2*4 by omega]⟩

/-- Reach a site in any prescribed odd class mod 4, with a new outgoing
edge at mesh 4. Two disjoint pairs ensure one site is not minimal. -/
theorem boost (w : Window R L H) (hl : L ≤ -pad) (hu : 6*pad ≤ H)
    (h₀ : R 0 1) (hz : z%2 = 1) :
    ∃ i : ℤ, 4*pad ≤ i ∧ i ≤ 5*pad ∧ i%4 = z%4 ∧ R 0 i ∧ R i (i+4) := by
  have h := large
  obtain ⟨i,hi,hi',he,hr⟩ := pair w hl hu
    (show 4*pad ≤ 4*pad+z%4 by omega) (by omega)
  obtain ⟨j,hj,hj',hf,hs⟩ := pair w hl hu
    (show 4*pad ≤ 4*pad+z%4+8 by omega) (by omega)
  rcases w.total (by omega : i ≠ j) with hp|hp
  · exact ⟨j,by omega,by omega,by omega,nonminimal w hl hu h₀ (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hp,hs⟩
  · exact ⟨i,by omega,by omega,by omega,nonminimal w hl hu h₀ (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hp,hr⟩

end Erdos195.Direction.Tunnel

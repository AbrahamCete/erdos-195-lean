import Erdos195.LocalSandwich

/-!
# A jump meets a coarse odd grid

A unit jump near 38 D forces a jump on columns 37,38,39 of the
grid with mesh D. Use a short local sandwich first, then seven
applications of tripling. Each one can round in three ways.
-/

namespace Erdos195.Direction.Window
open Directional

variable {R : RelationZ} {L H a d x z D h : ℤ}

theorem back_three (w : Window R L H) (hd : 0 < d)
    (hl : L ≤ a-64*d) (hu : a+64*d ≤ H) (hj : Jump R a d) :
    Jump R (a-4*d) (3*d) := by
  have hh := w.either (a := a-2*d) (by omega) hd (by omega)
  rw [show a-2*d+d = a-d by omega, show a-2*d+2*d = a by omega] at hh
  have hn : ¬R (a-d) a := by
    have hr := w.rising (a-d) d (by omega) hd (by omega)
    rw [show a-d+d = a by omega,show a-d+2*d = a+d by omega,
      show a-d+3*d = a+2*d by omega] at hr
    exact fun hc => hr hc hj.1 hj.2
  have h₁ := w.stretch_left (a := a-2*d) hd (by omega) (by omega)
    (by rw [show a-2*d+d = a-d by omega]; exact hh.resolve_right hn)
  have h₂ := w.stretch_left (a := a+d) hd (by omega) (by omega)
    (by rw [show a+d+d = a+2*d by omega]; exact hj.2)
  rw [show a-2*d-2*d = a-4*d by omega,show a-2*d+d = a-d by omega] at h₁
  rw [show a+d-2*d = a-d by omega, show a+d+d = a+2*d by omega] at h₂
  unfold Jump
  rw [show a-4*d+3*d = a-d by omega, show a-4*d+2*(3*d) = a+2*d by omega]
  exact ⟨h₁,h₂⟩

private theorem coarse_zero (w : Window R L H) (hj : Jump R 0 1)
    (hd : 0 < d) (ho : d%2 = 1) (hl : L ≤ -28000*d) (hu : 28000*d ≤ H)
    (ha : a ≤ 0) (he : a%2 = 0) (hr : 2 ≤ a+2*d) : Jump R a d := by
  obtain ⟨j,A,h₀,h₁,hs,h⟩ := local_sandwich w (M := 2*d) (by omega) (by omega) (by omega)
  have hn := hj.1
  have hp := hj.2
  norm_num at hn hp
  have heq : j = 0 := by
    by_contra hb
    have hc := (h 1 2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)).mp hp
    exact w.asymm hn ((h 1 0 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)).mpr hc)
  have hA := (h 0 1 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)).mp hn
  have hB : ¬A 2 := fun hb => w.asymm hp ((h 2 1 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)).mpr hb)
  refine ⟨(h a (a+d) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)).mpr (hs a 0 ha hA),?_⟩
  apply (w.total (by omega : a+d ≠ a+2*d)).resolve_right
  intro hc
  exact hB (hs _ _ hr ((h (a+2*d) (a+d) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)).mp hc))

private theorem coarse (w : Window R L H) (hj : Jump R x 1)
    (hd : 0 < d) (ho : d%2 = 1) (hl : L ≤ x-28000*d) (hu : x+28000*d ≤ H)
    (ha : a ≤ x) (he : a%2 = x%2) (hr : x+2 ≤ a+2*d) : Jump R a d := by
  have hw := w.affine x (A := -28000*d) (B := 28000*d) (d := 1)
    (by decide) (by omega) (by omega)
  have hh := hw.coarse_zero (a := a-x) (by simpa [Jump] using hj)
    hd ho le_rfl le_rfl (by omega) (by omega) (by omega)
  unfold Jump at hh
  dsimp only at hh
  rwa [show x+1*(a-x) = a by omega, show x+1*(a-x+d) = a+d by omega,
       show x+1*(a-x+2*d) = a+2*d by omega] at hh

private theorem meet (w : Window R (15*D) (61*D)) (hj : Jump R x 1)
    (hh : 0 < h) (ho : h%2 = 1) (hs : 28000*h ≤ 22*D)
    (n : ℕ) (hd : d = 3^n*h) (hu : d ≤ D) (ha : 37*D ≤ a) (hz : a+2*d ≤ 39*D)
    (he : a%2 = x%2) (hl : a ≤ x) (hr : x+2 ≤ a+2*d) : Jump R a d := by
  induction n generalizing a d with
  | zero =>
    simp only [pow_zero,one_mul] at hd
    exact w.coarse hj (by omega) (by omega) (by omega) (by omega) hl he hr
  | succ n ih =>
    let t := (3:ℤ)^n*h
    have heq : d = 3*t := by rw [hd,pow_succ]; unfold t; ring
    have ht : 0 < t := by unfold t; positivity
    rw [heq]
    by_cases h₁ : x+2 ≤ a+2*t
    · exact w.push_three ht (by omega) (by omega)
        (ih rfl (by omega) ha (by omega) he hl h₁)
    by_cases h₂ : x+2 ≤ a+4*t
    · have hq := w.middle_three ht (by omega) (by omega)
        (ih (a := a+2*t) rfl (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega))
      rwa [show a+2*t-2*t = a by omega] at hq
    · have hq := w.back_three ht (by omega) (by omega)
        (ih (a := a+4*t) rfl (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega))
      rwa [show a+4*t-4*t = a by omega] at hq

theorem observers (w : Window R (15*D) (61*D)) (hj : Jump R x 1)
    (hD : D = 2187*h) (hh : 0 < h) (ho : h%2 = 1)
    (hx : x%2 = 1) (hl : 37*D ≤ x) (hr : x < 39*D) :
    Jump R (37*D) D := by
  exact w.meet hj hh ho (by omega) 7 (by norm_num; omega)
    le_rfl le_rfl (by omega) (by omega) hl (by omega)

end Erdos195.Direction.Window

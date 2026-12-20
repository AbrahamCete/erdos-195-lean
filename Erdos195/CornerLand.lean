import Erdos195.CornerLaunch

/-!
# An inward triple is forced after two sufficiently long wings

At most three of four simultaneous perturbations can have a landing
site which is first in its own list. Apply the tunnel lemma at the
remaining perturbation, once at each of the meshes 1, 2 and 1.
-/

namespace Erdos195.Corner

open Direction

variable {R : RelationZ} {t l r u x z c d : ℤ}

private theorem except (w : Line R) (f : ℤ → ℤ) (hf : Function.Injective f) :
    ∃ k : ℤ, ∀ i : ℤ, 0 ≤ i → i ≤ 3 → i ≠ k →
      ∃ j : ℤ, 0 ≤ j ∧ j ≤ 3 ∧ R (f j) (f i) := by
  by_cases h : ∀ i : ℤ, 0 ≤ i → i ≤ 3 → ∃ j : ℤ, 0 ≤ j ∧ j ≤ 3 ∧ R (f j) (f i)
  · exact ⟨0,fun i hi hi' _ => h i hi hi'⟩
  push Not at h
  obtain ⟨k,hk,hk',hm⟩ := h
  exact ⟨k,fun i hi hi' ne => ⟨k,hk,hk',(w.total (hf.ne ne.symm)).resolve_right (hm i hi hi')⟩⟩

private theorem spare (a b c : ℤ) :
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ 3 ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c := by
  by_contra! h
  have := h 0 (by decide) (by decide)
  have := h 1 (by decide) (by decide)
  have := h 2 (by decide) (by decide)
  have := h 3 (by decide) (by decide)
  omega

private theorem unit (w : Window R t (2*t+r-1)) (hl : t+width ≤ c) (hu : d+width < 2*t+r)
    (hcd : c < d) (hp : (d-c)%2 = 1) (hi : R c (c+1))
    (hz : z%2 = d%2) (ha : z-d ≤ 144) (hb : d-z ≤ 144) (hr : R z d) : R c d := by
  have hh : |z-d| ≤ 144 := abs_le.mpr ⟨by omega,ha⟩
  have ht : 4* |z-d| *Tunnel.pad ≤ width := by unfold width Tunnel.pad; omega
  exact Tunnel.chord w (by decide : (0:ℤ) < 1) (by omega : 0 < d-c) hp
    (by omega) (by omega : (z-d)%2 = 0) (by omega) (by omega) (by omega) hi hr

private theorem double (w : Window R t (2*t+r-1)) (hl : t+width ≤ c) (hu : d+width < 2*t+r)
    (hcd : c < d) (hp : (d-c)%4 = 2) (hi : R c (c+2))
    (hz : z%4 = d%4) (ha : z-d ≤ 144) (hb : d-z ≤ 144) (hr : R z d) : R c d := by
  have hh : |z-d| ≤ 144 := abs_le.mpr ⟨by omega,ha⟩
  have ht : 4* |z-d| *Tunnel.pad ≤ width := by unfold width Tunnel.pad; omega
  exact Tunnel.chord w (by decide : (0:ℤ) < 2) (by omega : 0 < (d-c)/2) (by omega)
    (by omega) (by omega : ((z-d)/2)%2 = 0) (by omega) (by omega) (by omega) hi hr

private theorem land (h : Stage R t l r) (w : Window R t (2*t+r-1))
    (p : Launch R t l r u x z)
    (e₁ : ∃ j : ℤ, -3 ≤ j ∧ j ≤ 3 ∧ R (3*z+4*u+48*j) (3*z+4*u))
    (e₂ : ∃ j : ℤ, -3 ≤ j ∧ j ≤ 3 ∧ R (4*z-5*x+4*j) (4*z-5*x))
    (e₃ : ∃ j : ℤ, -3 ≤ j ∧ j ≤ 3 ∧ R (4*z+2*u-3*x+28*j) (4*z+2*u-3*x)) : False := by
  have hu := p.anchor
  have hx := p.left
  have hz := p.middle
  apply h.trade p.toAdmissible
  · obtain ⟨j,hj,hj',he⟩ := e₁
    have := p.odd₁
    exact unit w p.lower₁ p.upper₁ (by omega) (by omega) p.rise₁
      (by omega) (by omega) (by omega) he
  · obtain ⟨j,hj,hj',he⟩ := e₂
    have := p.even₂
    exact double w p.lower₂ p.upper₂ (by omega) (by omega) p.rise₂
      (by omega) (by omega) (by omega) he
  · obtain ⟨j,hj,hj',he⟩ := e₃
    have := p.odd₃
    exact unit w p.lower₃ p.upper₃ (by omega) (by omega) p.rise₃
      (by omega) (by omega) (by omega) he

/-- The two excess lengths have an absolute threshold, independent of t.
In particular the final wing cannot be in any three-free order. -/
theorem Stage.force (h : Stage R t l r) (ht : 512*width ≤ t)
    (hl : 256*width ≤ l) (hr : 256*width ≤ r) : ∃ a d, Inward R t r a d := by
  by_contra hn
  have hh := wide
  have w := h.window (by omega) (by omega) hn
  obtain ⟨u,x,z,hp⟩ := launches w ht hl hr
  obtain ⟨a,ha⟩ := except h.toLine (fun i => 3*z+4*u+48*i) (by intro i j; dsimp; omega)
  obtain ⟨b,hb⟩ := except h.toLine (fun i => 4*z-5*x+4*i) (by intro i j; dsimp; omega)
  obtain ⟨c,hc⟩ := except h.toLine (fun i => 4*z+2*u-3*x+28*i) (by intro i j; dsimp; omega)
  obtain ⟨i,hi,hu',h₁,h₂,h₃⟩ := spare a b c
  apply land h w (hp i hi hu')
  · obtain ⟨j,hj,hj',he⟩ := ha i hi hu' h₁
    refine ⟨j-i,by omega,by omega,?_⟩
    convert he using 1 <;> ring
  · obtain ⟨j,hj,hj',he⟩ := hb i hi hu' h₂
    refine ⟨j-i,by omega,by omega,?_⟩
    convert he using 1 <;> ring
  · obtain ⟨j,hj,hj',he⟩ := hc i hi hu' h₃
    refine ⟨j-i,by omega,by omega,?_⟩
    convert he using 1 <;> ring

end Erdos195.Corner

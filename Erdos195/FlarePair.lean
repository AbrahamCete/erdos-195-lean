import Erdos195.FlareWindow

/-! # Inward witnesses in the original progression -/

namespace Erdos195.Flare
open Tide Surge

variable {p : Ranking} {x d g : ℤ}

private theorem uncover {W : ℤ} (h : ¬ Clear p x d W) :
    ∃ i t : ℤ, x ≤ 2*(x+d*i) ∧ 0 < t ∧ d*t * (d*t) ≤ W ∧ Desc p (x+d*i) (d*t) := by
  unfold Clear at h
  push Not at h
  obtain ⟨i,t,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨i,t,h₁,h₂,h₃,?_⟩
  unfold Desc lane at h₄
  rwa [show x+d*(i+2*t) = x+d*i+2*(d*t) by ring,
    show x+d*(i+t) = x+d*i+d*t by ring] at h₄

/-- Two increasing triples with the same step, same line and start
gap dg force a decreasing triple on that same line. Its *squared*
step costs only O(d²g); its start is at least x/2. -/
theorem pair (hp : Function.Injective p) (hd : 0 < d) (hg : 0 < g) (hx : 0 < x)
    (hcost : 4*toll d (g+108) ≤ x*x)
    (hf : ∀ a : ℤ, x ≤ 2*a → Guard p a)
    (h₁ : Asc p x d) (h₂ : Asc p (x+d*g) d) :
    ∃ i t : ℤ, x ≤ 2*(x+d*i) ∧ 0 < t ∧ d*t * (d*t) ≤ toll d (g+108) ∧
      Desc p (x+d*i) (d*t) := by
  apply uncover
  intro hc
  obtain ⟨n,hn,w,h⟩ := screen hp hd (by omega : 0 < g+108) hx hcost hf hc
  have ha : Asc (lane p x d) 0 1 := by
    simpa [Asc,lane,mul_comm d (2:ℤ)] using h₁
  have hb : Asc (lane p x d) g 1 := by
    unfold Asc lane
    rw [show x+d*(g+1)=x+d*g+d by ring, show x+d*(g+2*1)=x+d*g+2*d by ring]
    exact h₂
  have := w.access.spacing (by omega) (by simpa using h) hg ha hb
  omega

/-- A single rise-pair suffices when enough old points are available
independently of its spatial location. -/
theorem single (hp : Function.Injective p) {T : ℤ} (ht : 0 ≤ T)
    (hf : ∀ a ≥ T, Guard p a) (hx : 2*T+400 ≤ x)
    (hcost : 4*toll 1 (x+108) ≤ x*x)
    (he : ∀ a, T ≤ a → a ≤ T+102 → ∀ u, x-56 ≤ u → u ≤ x+7 → p a < p u)
    (h : Asc p x 1) :
    ∃ z t : ℤ, x ≤ 2*z ∧ 0 < t ∧ t*t ≤ toll 1 (x+108) ∧ Desc p z t := by
  have hn : ¬ Clear p x 1 (toll 1 (x+108)) := by
    intro hc
    obtain ⟨n,h₁,w,_⟩ := screen hp (by decide : (0:ℤ) < 1) (by omega : 0 < x+108)
      (by omega) hcost (fun a ha => hf a (by omega)) hc
    let a := T+100+(x-T+1)%2-x
    have hm (b : ℤ) (hl : a-100 ≤ b) (hu : b ≤ a+1) :
        Marker (lane p x 1) (-100) b 0 := by
      unfold a at hl hu
      refine ⟨lane_guard (hf _ (by omega)) (by decide : (0:ℤ) < 1),
        .inr (fun t ht' hu' => he _ (by omega) (by omega) _ (by omega) (by omega))⟩
    have hh : Asc (lane p x 1) 0 1 := by simpa [Asc,lane] using h
    exact w.access.ripple (x := a) hh (by omega) (by unfold a; omega) (by unfold a; omega)
      (by unfold a; omega) (hm a (by omega) (by omega))
      (hm (a+1) (by omega) le_rfl) (hm (a-100) le_rfl (by omega))
  obtain ⟨i,t,h₁,h₂,h₃,h₄⟩ := uncover hn
  exact ⟨_,t,h₁,h₂,by simpa using h₃,by simpa only [one_mul t] using h₄⟩

end Erdos195.Flare

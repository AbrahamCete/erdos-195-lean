import Erdos195.EndpointForcing

/-! # Odd extensions of an even-step increasing triple -/

namespace Erdos195.Endpoint
open Chord

variable {p : Ranking} {x h L U : ℤ} {G : ℕ}

def Arms (p : Ranking) (x h : ℤ) (G : ℕ) : Prop :=
  (∀ t : ℤ, t%2 = 1 → |t| ≤ G → p (x+2*h) < p (x+2*h+t)) ∨
  (∀ t : ℤ, t%2 = 1 → |t| ≤ G → p (x-t) < p x)

def margin (G : ℕ) : ℤ := toll G + G + 27

private theorem reserve (hx : Core L U (margin G) x) {t : ℤ} (ht : |t| ≤ G) :
    Core (L+23) (U-27) (toll G) (x+t) := by
  unfold Core Band margin at *
  rw [abs_le] at ht
  omega

private theorem stay (hx : Core L U (margin G) x) :
    Core (L+23) (U-27) (toll G) x := by
  simpa only [add_zero] using reserve hx (t := 0) (by simp)

theorem arms (hp : Function.Injective p) (h4 : FourFree p) (hn : ¬ Hit p L U 5)
    (hg : 0 < G) (ha : Core L U (margin G) x) (hc : Core L U (margin G) (x+2*h)) :
    Arms p x h G := by
  have H := flat hp hn
  have h₀ : Dyadic 1 := ⟨0,by simp⟩
  have ia := (stay ha).band (toll_nonneg _)
  have ic := (stay hc).band (toll_nonneg _)
  by_cases hf : Fast p 1 x
  · have hfc := (H.preserve (by decide) h₀ (by decide) ia ic
      (show x+2*h=x+2*1*h by ring)).mpr hf
    left
    intro t ht hb
    exact bridge hp H (Guard.of_free h4) hg (stay hc) (reserve hc hb)
      (by omega) (by rwa [add_sub_cancel_left]) hfc
  right
  intro t ht hb
  have hw : Core (L+23) (U-27) (toll G) (x-t) := by
    rw [sub_eq_add_neg]
    exact reserve ha (by rwa [abs_neg])
  have hw' := hw.band (toll_nonneg _)
  have hfv := (H.toggle (by decide) h₀ (by decide) ia hw'
    (show x-t = x+1*(-t) by omega) (by omega)).mpr hf
  exact bridge hp H (Guard.of_free h4) hg hw (stay ha)
    (by omega) (by rwa [show x-(x-t)=t by omega]) hfv

/-- Either there is already a bounded error pattern, or all the
neighbouring odd displacements on one side of the triple work. -/
theorem fan (hp : Function.Injective p) (h4 : FourFree p)
    (hg : 0 < G) (ha : Core L U (margin G) x) (hc : Core L U (margin G) (x+2*h)) :
    Miss p L U 5 ∨ Arms p x h G := by
  by_cases ht : Hit p L U 5
  · exact Or.inl (ht.miss h4)
  exact Or.inr (arms hp h4 ht hg ha hc)

theorem Arms.miss (a : Arms p x h G)
    (ha : Core L U (margin G) x) (hc : Core L U (margin G) (x+2*h))
    (h₁ : p x < p (x+h)) (h₂ : p (x+h) < p (x+2*h))
    (hh : h%2 = 0) (hb : |h|+1 ≤ G) :
    Miss p L U |h| := by
  have t := toll_nonneg G
  have h₀ : h ≠ 0 := by intro he; simp [he] at h₁
  unfold Core Band margin at ha hc
  rw [abs_eq_max_neg] at hb
  have hx : Band L U x := by unfold Band; omega
  have hy : Band L U (x+h) := by unfold Band; omega
  have hz : Band L U (x+2*h) := by unfold Band; omega
  rcases a with arm | arm
  · have he := arm (h+1) (by omega) (by rw [abs_le]; omega)
    refine ⟨_,_,_,_,hx,hy,hz,?_,Or.inl ?_,?_,h₁,h₂,he⟩
    · unfold Band; omega
    · unfold Tilt; simp only [abs_eq_max_neg]; omega
    rw [abs_eq_max_neg]; omega
  have he := arm (h+1) (by omega) (by rw [abs_le]; omega)
  refine ⟨_,_,_,_,?_,hx,hy,hz,Or.inr ?_,?_,he,h₁,h₂⟩
  · unfold Band; omega
  · unfold Tilt; simp only [abs_eq_max_neg]; omega
  rw [abs_eq_max_neg]; omega

end Erdos195.Endpoint

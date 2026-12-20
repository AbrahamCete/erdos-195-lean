import Erdos195.PaletteMerge

/-!
# Directional safety survives the priority merge
-/

namespace Erdos195.Palette

def Safe (p : ℕ → ℕ) : Prop := Escape.Forward p ∧ ReverseSafe p

variable {p q r : ℕ → ℕ} {a b j t : ℕ} {H : ℕ → ℕ}

theorem Agrees.compare (g : Agrees p j q) (ha : a%2 = j) (hb : b%2 = j) :
    p a < p b ↔ q (a/2) < q (b/2) := by
  have he := g (a/2) (b/2)
  rwa [show 2*(a/2)+j = a by omega,show 2*(b/2)+j = b by omega] at he

private theorem forward (g : Agrees p j q) (hq : Safe q)
    (ht : 0 < t) (ha : a%2 = j) (hd : t%2 = 0)
    (h₁ : p a < p (a+t)) (h₂ : p (a+t) < p (a+2*t))
    (h₃ : p (a+2*t) < p (a+3*t)) : False := by
  rw [g.compare ha (by omega)] at h₁
  rw [g.compare (by omega) (by omega)] at h₂ h₃
  rw [show (a+t)/2 = a/2+t/2 by omega] at h₁ h₂
  rw [show (a+2*t)/2 = a/2+2*(t/2) by omega] at h₂ h₃
  rw [show (a+3*t)/2 = a/2+3*(t/2) by omega] at h₃
  exact hq.1 _ _ (by omega) h₁ h₂ h₃

private theorem backward (g : Agrees p j q) (hq : Safe q)
    (ht : 0 < t) (ha : a%2 = j) (hd : t%2 = 0)
    (h₁ : p (a+2*t) < p (a+t)) (h₂ : p (a+t) < p a) : False := by
  rw [g.compare (by omega) ha] at h₂
  rw [g.compare (by omega) (by omega)] at h₁
  rw [show (a+t)/2 = a/2+t/2 by omega] at h₁ h₂
  rw [show (a+2*t)/2 = a/2+2*(t/2) by omega] at h₁
  exact hq.2 _ _ (by omega) h₁ h₂

theorem safe (hj : j ≤ 1) (g : Agrees r j p) (e : Agrees r (1-j) q)
    (d : Speed r j (fun y => max (H y) (2*y))) (hp : Safe p) (hq : Safe q) : Safe r := by
  have fast (x y : ℕ) (hx : x%2 = j) (hy : y%2 ≠ j) (hb : x ≤ 2*y) :
      r x < r y := d x y hx hy (hb.trans (le_max_right _ _))
  constructor
  · intro a t ht h₁ h₂ h₃
    by_cases hd : t%2 = 0
    · by_cases ha : a%2 = j
      · exact forward g hp ht ha hd h₁ h₂ h₃
      exact forward e hq ht (a := a) (by omega) hd h₁ h₂ h₃
    by_cases ha : a%2 = j
    · exact h₂.not_ge (fast _ _ (by omega) (by omega) (by omega)).le
    exact h₃.not_ge (fast _ _ (by omega) (by omega) (by omega)).le
  intro a t ht h₁ h₂
  by_cases hd : t%2 = 0
  · by_cases ha : a%2 = j
    · exact backward g hp ht ha hd h₁ h₂
    exact backward e hq ht (a := a) (by omega) hd h₁ h₂
  by_cases ha : a%2 = j
  · exact h₂.not_ge (fast _ _ (by omega) (by omega) (by omega)).le
  exact h₁.not_ge (fast _ _ (by omega) (by omega) (by omega)).le

end Erdos195.Palette

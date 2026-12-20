import Erdos195.SwitchOrder

/-!
# Checking all old triples and all one-ray tail demands

The exposure check is not substituted for closure: we prove both.
The negative half of the check uses the opposite raw order.
-/

namespace Erdos195.Switch

variable {p : Ranking} {N : ℕ} {f : ℤ}

private theorem rail (hf : f = 0 ∨ f = 1) (hp : Sorted p N f)
    (hn : ∀ x y, x%2 = f → y%2 ≠ f → x < 0 → y < 0 → p x < N → p y < N → p y < p x)
    (hl : ∀ x y : ℤ, x%2 = f → y%2 ≠ f → 0 ≤ x → x < y → p y < N →
      p x < N ∧ p (2*y-x) < N)
    (hc : ∀ x y : ℤ, x%2 = f → y%2 ≠ f → x < 0 → 0 ≤ y →
      p x < p y → p y < N → p (2*y-x) < N) : Rail p N f := by
  have serve (x y : ℤ) (hx : x%2 = f) (hy : y%2 ≠ f) (h₀ : 0 ≤ y)
      (ht : p x < p y) (hu : p y < N) (hz : 0 ≤ 2*y-x) : p (2*y-x) < N := by
    by_cases hm : x < 0
    · exact hc x y hx hy hm h₀ ht hu
    by_cases he : x < y
    · exact (hl x y hx hy (by omega) he hu).2
    exact (hl (2*y-x) y (by omega) hy hz (by omega) hu).1
  refine ⟨⟨hf,?_,?_⟩,hp,?_⟩
  · intro x y hx hy h₀ he hu
    exact hp x y hx hy h₀ (by omega) (hl x y hx hy h₀ he hu).1 hu
  · intro x y hx hy h₀ he ht hu
    exact .inl (serve x y hx hy h₀ ht hu (by omega))
  · rintro x y ⟨hd,ht,hu,hz,_⟩ h₀ _
    by_contra hy
    have hx : x%2 = f := by omega
    by_cases h : y < 0
    · exact lt_asymm ht (hn x y hx hy (by omega) h (ht.trans hu) hu)
    exact hz.not_gt (serve x y hx hy (by omega) ht hu h₀)

namespace Layout

theorem rails (h : Layout p N f) (hm : Mixed p N) :
    Rail p N f ∧ Rail (back p) N f := by
  have H := h.law hm
  constructor
  · apply rail h.bit h.pos h.neg H.positive
    intro x y hx hy hl hr he hg
    exact H.cross x y hx hy hl hr (he.trans hg) hg
  · apply rail h.bit
    · intro x y hx hy hl hr he hg
      exact h.neg (-1-y) (-1-x) (by omega) (by omega) (by omega) (by omega) hg he
    · intro x y hx hy hl hr he hg
      exact h.pos (-1-y) (-1-x) (by omega) (by omega) (by omega) (by omega) hg he
    · intro x y hx hy hl hr he
      have hh := H.negative (-1-y) (-1-x) (by omega) (by omega) (by omega) (by omega) he
      unfold back
      rw [show -1-(2*y-x) = 2*(-1-y)-(-1-x) by omega]
      exact hh
    · intro x y hx hy hl hr he hg
      exact (lt_asymm he (h.first (-1-y) (-1-x) (by omega) (by omega) hg (he.trans hg))).elim

/-- Only triples crossing the sign boundary are possible. Their
fourth point is paid for via the last pair of the triple. -/
theorem close (h : Layout p N f) (a b : ℤ) (hd : a%2 ≠ b%2)
    (ht : p a < p b) (hu : p b < p (2*b-a)) (hc : p (2*b-a) < N) :
    p (3*b-2*a) < p (2*b-a) := by
  have hf := h.bit
  have hb := hu.trans hc
  have ha := ht.trans hb
  have bot : a < 0 := by
    by_contra! h₁
    have h₂ : 0 ≤ b := by
      by_contra! hs
      exact lt_asymm ht (h.first b a hs h₁ hb ha)
    have h₃ : 0 ≤ 2*b-a := by
      by_contra! hs
      exact lt_asymm hu (h.first (2*b-a) b hs h₂ hc hb)
    by_cases g : b%2 = f
    · exact lt_asymm ht (h.pos b a g (by omega) h₂ h₁ hb ha)
    exact lt_asymm hu (h.pos (2*b-a) b (by omega) g h₃ h₂ hc hb)
  have top : 0 ≤ 2*b-a := by
    by_contra! h₃
    have h₂ : b < 0 := by omega
    by_cases g : b%2 = f
    · exact lt_asymm hu (h.neg b (2*b-a) g (by omega) h₂ h₃ hb hc)
    exact lt_asymm ht (h.neg a b (by omega) g bot h₂ ha hb)
  have bit : b%2 = f := by
    by_contra he
    by_cases hs : b < 0
    · exact lt_asymm ht (h.neg a b (by omega) he bot hs ha hb)
    exact lt_asymm hu (h.pos (2*b-a) b (by omega) he top (by omega) hc hb)
  have H := h.law ⟨⟨a,bot,ha⟩,2*b-a,top,hc⟩
  apply h.pos (3*b-2*a) (2*b-a) (by omega) (by omega) (by omega) top _ hc
  rw [show 3*b-2*a = 2*(2*b-a)-b by omega]
  by_cases hs : b < 0
  · exact H.cross b (2*b-a) bit (by omega) hs top hb hc
  exact (H.positive b (2*b-a) bit (by omega) (by omega) (by omega) hc).2

end Layout

theorem certified (h : Nodes (fun q => ∃ f, Layout q N f) p) :
    Closed p N ∧ Tight p N := by
  constructor
  · intro a b ht hu hc
    obtain ⟨k,r,x,y,hl,hr,hd,rfl,rfl⟩ := first_split a b
      (fun he => ht.ne (congrArg p he))
    obtain ⟨f,H⟩ := h k r hl hr
    rw [show 2*((2:ℤ)^k*y+r)-(2^k*x+r) = 2^k*(2*y-x)+r by ring] at hu hc ⊢
    rw [show 3*((2:ℤ)^k*y+r)-2*(2^k*x+r) = 2^k*(3*y-2*x)+r by ring]
    exact H.close x y hd ht hu hc
  · intro k r hl hr hm
    obtain ⟨f,H⟩ := h k r hl hr
    exact ⟨f,H.rails hm⟩

end Erdos195.Switch

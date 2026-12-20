import Erdos195.PaletteLaw
import Erdos195.PaletteTrain

/-!
# A second restriction specific to the full line

The speed condition compares only same-sign points. Its additive
allowance is one period, not a growing multiplicative error.
-/

namespace Erdos195.Palette

def NoFork (f : ℤ → ℕ) : Prop :=
  ∀ y h, f (y+3*h) < f (y+5*h) → f y ≤ f (y+h)

def Cone (f : ℤ → ℕ) (p : Ranking) (m : ℤ) : Prop :=
  ∃ N : ℕ, ∀ x y : ℤ, N ≤ x.natAbs →
    ((0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)) →
    3*(x.natAbs:ℤ) < 2*(y.natAbs:ℤ)+m → f x < f y → p x < p y

variable {p : Ranking} {f : ℤ → ℕ} {m u v : ℤ} {D k n : ℕ}

theorem NoFork.child (h : NoFork f) (j : ℕ) : NoFork (part j f) := by
  intro y t
  unfold part
  rw [show 2*(y+3*t)+(j:ℤ) = 2*y+j+3*(2*t) by ring,
    show 2*(y+5*t)+(j:ℤ) = 2*y+j+5*(2*t) by ring,
    show 2*(y+t)+(j:ℤ) = 2*y+j+2*t by ring]
  exact h _ _

private theorem clash (hm : 0 < m) (hp : Period m f)
    (g : ∀ x y : ℤ, n ≤ x.natAbs → ((0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)) →
      3*(x.natAbs:ℤ) < 2*(y.natAbs:ℤ)+m → f x < f y → p x < p y)
    (ht : Train p m u v n 1 D) (hs : f u < f v) : False := by
  obtain ⟨x,y,d,hx,hy,_,_,he⟩ := ht
  have hw : Stretch p n x y := by simpa using he 0 (by decide)
  have := hw.margin
  exact hw.win.not_ge (g x y hw.size.le hw.sign (by omega)
    (by rwa [hp x u hx,hp y v hy])).le

theorem Cone.no_fork (g : Cone f p m) (hi : Function.Injective p)
    (h4 : FourFree p) (hm : 0 < m) (hp : Period m f) : NoFork f := by
  obtain ⟨N,hN⟩ := g
  obtain ⟨D,hD⟩ := trains hi h4 1
  intro y h he
  by_contra! hh
  have ht := hD m (y+h) h hm N
  rw [show y+h+2*h = y+3*h by omega,show y+h+4*h = y+5*h by omega,
    add_sub_cancel_right] at ht
  exact ht.elim (fun h => clash hm hp hN h he) (fun h => clash hm hp hN h hh)

theorem Cone.probes (g : Cone f p m) (hm : 0 < m) :
    Probes f (fun x => p x) m := by
  obtain ⟨N,hN⟩ := g
  refine ⟨N+4*m.natAbs+1,fun b a hb ha he => ⟨fun h₁ h₂ => ?_,fun h₁ h₂ => ?_⟩⟩
  · simp only [stamp,Int.toNat_of_nonneg (show 0 ≤ b by omega),
      Int.toNat_of_nonneg (show 0 ≤ 2*b-a by omega)]
    exact hN _ _ (by omega) (by omega) (by omega) h₂
  simp only [stamp,Int.toNat_of_nonneg (show 0 ≤ 2*b-a by omega),
    Int.toNat_of_nonneg (show 0 ≤ 3*b-2*a by omega)]
  exact hN _ _ (by omega) (by omega) (by omega) h₂

theorem Cone.binary (g : Cone f p (modulus k n)) (hi : Function.Injective p)
    (h4 : FourFree p) (hp : Period (modulus k n) f) : Binary k f := by
  apply (g.probes (modulus_pos k n)).binary _ _ hp
  · exact hi.comp Nat.cast_injective
  intro a t _ h₁ h₂ h₃
  apply h4 a (↑(a+t:ℕ)) h₁
  · convert h₂ using 2; push_cast; ring
  convert h₃ using 1
  all_goals push_cast; congr 1; ring

end Erdos195.Palette

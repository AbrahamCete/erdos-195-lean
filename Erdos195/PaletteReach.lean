import Erdos195.PaletteTree

/-!
# Reaching opposite grandchildren from any point of the other child

Both coefficients 3 and 5 act surjectively modulo a power of two.
This remains useful when the child labels have ties.
-/

namespace Erdos195.Palette

variable {f : ℤ → ℕ} {k : ℕ}

theorem Binary.period (g : Binary k f) : Period ((2:ℤ)^k) f := by
  induction k generalizing f with
  | zero => exact fun x y _ => g x y
  | succ k ih =>
    rintro x y ⟨z,hz⟩
    rw [pow_succ',mul_assoc] at hz
    let j := (x%2).toNat
    have hj : j = 0 ∨ j = 1 := by unfold j; omega
    have hs : Binary k (part j f) := by
      rcases hj with hj|hj
      · rw [hj]; exact g.2.1
      · rw [hj]; exact g.2.2
    have he := ih hs (x/2) (y/2) ⟨z,by omega⟩
    have hx : 2*(x/2)+(j:ℤ) = x := by unfold j; omega
    have hy : 2*(y/2)+(j:ℤ) = y := by unfold j; omega
    unfold part at he
    rwa [hx,hy] at he

private theorem hit (k : ℕ) (u v q : ℤ) :
    ∃ t z : ℤ, u+(2*q+1)*t-v = 2^k*z := by
  induction k with
  | zero => exact ⟨0,u-v,by ring⟩
  | succ k ih =>
    obtain ⟨t,z,hz⟩ := ih
    refine ⟨t+2^k*z,(q+1)*z,?_⟩
    calc
      _ = (u+(2*q+1)*t-v)+(2*q+1)*(2^k*z) := by ring
      _ = _ := by rw [hz]; ring

private theorem Binary.reach (g : Binary k f) (u v q : ℤ) :
    ∃ t : ℤ, let x := u+(2*q+1)*t
             f x = f v ∧ x%2 = v%2 := by
  obtain ⟨t,z,hz⟩ := hit (k+1) u v q
  rw [pow_succ] at hz
  have he := g.period (u+(2*q+1)*t) v ⟨2*z,by rw [← mul_assoc,hz]⟩
  refine ⟨t,he,?_⟩
  rw [mul_right_comm] at hz
  omega

def Flat (f : ℤ → ℕ) : Prop := ∀ x y, f x = f y

theorem across (h : ¬ Flat f) : ∃ x y, f x < f y ∧ x%2 ≠ y%2 := by
  by_contra! hh
  have he (x y : ℤ) (hd : x%2 ≠ y%2) : f x = f y := by
    rcases lt_trichotomy (f x) (f y) with hw|hw|hw
    · exact (hd (hh x y hw)).elim
    · exact hw
    exact (hd.symm (hh y x hw)).elim
  apply h
  intro x y
  by_cases hd : x%2 = y%2
  · exact (he x (x+1) (by omega)).trans (he (x+1) y (by omega))
  exact he x y hd

theorem Binary.route (g : Binary k f) (hn : ¬ Flat f) (v e : ℤ) (he : e%2 = 1) :
    ∃ t : ℤ, f (v+3*t+e) < f (v+5*t+2*e) := by
  obtain ⟨x,y,hxy,hd⟩ := across hn
  obtain ⟨t,ht,ht'⟩ := g.reach (v+e) x 1
  obtain ⟨u,hu,hu'⟩ := g.reach (v+2*e) y 2
  rw [show v+e+(2*1+1)*t = v+3*t+e by ring] at ht ht'
  rw [show v+2*e+(2*2+1)*u = v+5*u+2*e by ring] at hu hu'
  have hc := g.split.align hxy hd (u := v+3*u+e) (v := v+5*t+2*e) (by omega) (by omega)
  by_contra! h
  have := h t
  have := h u
  omega

end Erdos195.Palette

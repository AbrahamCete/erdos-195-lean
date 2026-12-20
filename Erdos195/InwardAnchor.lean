import Erdos195.InwardView

/-!
# Stabilization at a fixed split

A marker of parity j controls a future jump of the other parity.
The marker can lie on either side of the forbidden central zone.
-/

namespace Erdos195.Inward
open Directional

abbrev gain : ℤ := 8388608

namespace View
variable {K : ℕ} {v : View K} {T j a x : ℤ}

structure Marker (v : View K) (T j : ℤ) : Prop where
  level : v.V ≤ T
  mesh : v.d ≤ T
  point : ∃ a : ℤ, a%2 = j ∧ -T ≤ v.u a ∧ v.u a ≤ T ∧
    ∀ z, z%2 ≠ j → 2*T ≤ v.u z → v.p a < v.p z

def Sign (v : View K) (T j : ℤ) : Prop :=
  ∀ x : ℤ, T ≤ v.u x → (v.p x < v.p (x+1) ↔ x%2 = j)

structure Phase (v : View K) (j : ℤ) : Prop where
  bit : 0 ≤ j ∧ j < 2
  sign : ∃ T : ℤ, v.Sign T j

theorem Sign.weaken (h : v.Sign T j) {B : ℤ} (hb : T ≤ B) : v.Sign B j :=
  fun x hx => h x (hb.trans hx)

private theorem distant {v : View 0} (ha : -T ≤ v.u a) (hm : v.V ≤ T)
    (hx : gain*T ≤ v.u x) (hb : v.u a ≤ T) :
    Cone.Distant (fun i j => v.R (a+i) (a+j)) (x-a) := by
  intro i h hh hi hi'
  have hw := mul_le_mul_of_nonneg_left hi' v.step.le
  rw [mul_sub,show v.d*(39*(i+2*h)) = 39*(v.d*(i+2*h)) by ring,
    show v.d*(195*i) = 195*(v.d*i) by ring] at hw
  have hs := v.add a (x-a)
  rw [show a+(x-a) = x by omega] at hs
  have hp := v.pos
  have hz : Zone v.u v.V (a+i) h := by
    left
    rw [show a+i+2*h = a+(i+2*h) by omega,v.add a i,v.add a (i+2*h)]
    have hu' := mul_le_mul_of_nonneg_left hi v.step.le
    rw [show v.d*(39*i) = 39*(v.d*i) by ring] at hu'
    unfold gain at hx
    exact ⟨hh,by omega,by simp only [Nat.cast_zero, zero_mul, zero_add]; omega,.inl rfl⟩
  have hf := v.avoid _ _ hz
  rw [show a+i+h = a+(i+h) by omega, show a+i+2*h = a+(i+2*h) by omega] at hf
  exact hf

theorem Marker.block {v : View 0} (h : v.Marker T j) (hx : gain*T ≤ v.u x)
    (he : x%2 ≠ j) : ¬ Jump v.R x 1 := by
  intro hj
  obtain ⟨a,hj',ha,hb,hp⟩ := h.point
  have hd := h.mesh
  have ht := h.level
  have hh := v.pos
  have h₀ := v.add a (x-a)
  rw [show a+(x-a) = x by omega] at h₀
  have hw : 4000000 ≤ x-a := by
    by_contra! hlt
    have hu := mul_lt_mul_of_pos_left hlt v.step
    rw [mul_comm v.d 4000000] at hu
    unfold gain at hx
    omega
  have hf : Cone.AscendingFree (fun i j => v.R (a+i) (a+j)) := by
    intro i d h'
    simpa only [add_assoc] using v.rise (a+i) d h'
  have hl := v.line.pull (s := fun i => a+i) (fun _ _ hz => add_left_cancel hz)
  have hg : Jump (fun i j => v.R (a+i) (a+j)) (x-a) 1 := by
    unfold Jump
    dsimp only
    rw [show a+(x-a) = x by omega, show a+(x-a+1) = x+1 by omega,
      show a+(x-a+2*1) = x+2*1 by omega]
    exact hj
  obtain ⟨z,hz,h₁,_,hr⟩ := Cone.observer hl hf (distant ha ht hx hb) hw (by omega) hg
  have hu := mul_le_mul_of_nonneg_left h₁ v.step.le
  rw [show v.d*(3*z) = 3*(v.d*z) by ring] at hu
  have he' : 2*T ≤ v.u (a+z) := by rw [v.add]; unfold gain at hx; omega
  exact not_lt_of_ge (hp (a+z) (by omega) he').le (by simpa [R] using hr)

theorem no_dip (v : View 0) (hx : v.V ≤ v.u x) (hm : v.d ≤ v.u x) :
    v.p x < v.p (x+1) ∨ v.p (x+1) < v.p (x+2) := by
  by_contra hn
  have he : Zone v.u v.V x 1 := by
    left
    rw [v.add x (2*1)]
    exact ⟨by decide,hx,by simp only [Nat.cast_zero, zero_mul, zero_add]; have := v.pos; omega,.inl rfl⟩
  obtain ⟨hl,hr⟩ := not_or.mp hn
  have h₁ := v.inj.ne (show x ≠ x+1 by omega)
  have h₂ := v.inj.ne (show x+1 ≠ x+2 by omega)
  exact v.avoid x 1 he (by rw [show (2:ℤ)*1 = 2 by decide]; omega) (by omega)

end View
end Erdos195.Inward

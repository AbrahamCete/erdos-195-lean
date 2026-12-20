import Erdos195.ApertureSynchronize

/-!
# Propagating one wrong unit comparison

A rise always has two further same-parity rises on one side. A
low marker moves the rise to within nine steps of its reflection.
Two separated markers of the same bit and a third of the opposite
bit therefore rule out jumps, without any recurrence assumption.
-/

namespace Erdos195.Direction.Corridor

variable {R : RelationZ} {O H x y z : ℤ}

theorem zigzag (w : Corridor R O H) (ho : O ≤ x) (hxy : x < y) (hyz : y < z)
    (hu : z+1-x ≤ 4*H) (hp : x%2 ≠ y%2) (hq : y%2 ≠ z%2)
    (hx : R x (x+1)) (hy : R y (y+1)) (hz : R z (z+1)) : False := by
  have hh := w.pos
  obtain ⟨j,A,h₁,h₂,hn,hr⟩ := w.plate ho (by decide : (0:ℤ) < 1) (by omega)
  simp only [one_mul] at hr
  by_cases hj : j = 0
  · have hs := hr (z-x) (z-x+1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have ht := hr (y-x+1) (y-x) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    rw [show x+(z-x) = z by omega,show x+(z-x+1) = z+1 by omega] at hs
    rw [show x+(y-x+1) = y+1 by omega,show x+(y-x) = y by omega] at ht
    exact w.asymm hy (ht.mpr (hn _ _ (by omega) (hs.mp hz)))
  · have hs := hr (y-x) (y-x+1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have ht := hr 1 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show x+(y-x+1) = y+1 by omega,show x+(y-x) = y by omega] at hs
    rw [add_zero] at ht
    exact w.asymm hx (ht.mpr (hn _ _ (by omega) (hs.mp hy)))

theorem thicken (w : Corridor R O H) (ho : O ≤ x-4) (hh : 1000 ≤ H)
    (hx : R x (x+1)) :
    ∃ b, x-4 ≤ b ∧ b ≤ x ∧ b%2 = x%2 ∧
      ∀ i : ℤ, 0 ≤ i → i ≤ 2 → R (b+2*i) (b+2*i+1) := by
  obtain ⟨j,A,h₁,h₂,hn,hr⟩ := w.plate (show O ≤ x by omega)
    (by decide : (0:ℤ) < 1) (by omega)
  simp only [one_mul] at hr
  by_cases hj : j = 0
  · have hs := hr 0 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [add_zero] at hs
    refine ⟨x-4,by omega,by omega,by omega,fun i hi hi' => ?_⟩
    have ht := hr (2*i-4) (2*i-3) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    rw [show x-4+2*i = x+(2*i-4) by omega,show x+(2*i-4)+1 = x+(2*i-3) by omega]
    exact ht.mpr (hn _ _ (by omega) (hs.mp hx))
  · have hs := hr 1 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [add_zero] at hs
    refine ⟨x,by omega,le_rfl,rfl,fun i hi hi' => ?_⟩
    have ht := hr (2*i+1) (2*i) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    rw [show x+(2*i+1) = x+2*i+1 by omega] at ht
    exact (w.total (by omega : x+2*i ≠ x+2*i+1)).resolve_right
      (fun he => w.asymm hx (hs.mpr (hn _ _ (by omega) (ht.mp he))))

end Erdos195.Direction.Corridor

namespace Erdos195.Inward.View

variable {K : ℕ} {v : View K} {A T a x j : ℤ}

def Fare (K : ℕ) (A : ℤ) := 1000 ≤ A ∧ ∀ (v : View K) (x : ℤ),
  2*v.V ≤ v.u x → A*v.d^(K+1) ≤ v.u x → v.Room x 12

theorem fare_exists (K : ℕ) : ∃ A, Fare K A := by
  obtain ⟨A,ha,hA⟩ := room_cost K 12 (by decide)
  exact ⟨A,ha,fun v x => hA v x (v.select.imp_right And.right)⟩

theorem Fare.ready (h : Fare K A) (hv : v.V ≤ T) (hd : v.d^(K+1) ≤ T)
    (hx : A*T ≤ v.u x) : v.Room x 12 := by
  have := v.pos
  have := mul_le_mul_of_nonneg_right h.1 (show 0 ≤ T by omega)
  exact h.2 v x (by omega)
    ((mul_le_mul_of_nonneg_left hd (by have := h.1; omega)).trans hx)

theorem Fare.reflect_rise (h : Fare K A) (hv : v.V ≤ T) (hd : v.d^(K+1) ≤ T)
    (ha : -T ≤ v.u a) (ha' : v.u a ≤ T)
    (he : ∀ z, z%2 ≠ a%2 → 2*T ≤ v.u z → v.p a < v.p z)
    (hx : 2*A*T ≤ v.u x) (hp : a%2 ≠ x%2) (hr : v.p x < v.p (x+1)) :
    ∃ y, 2*x-a-7 ≤ y ∧ y ≤ 2*x-a+9 ∧ y%2 = x%2 ∧ v.p y < v.p (y+1) := by
  have h₀ := v.pos
  have := v.mesh.trans hd
  have h₁ := mul_le_mul_of_nonneg_right h.1 (show 0 ≤ T by omega)
  rw [mul_assoc] at hx
  have ht : A*T ≤ v.u (x-4) := by
    rw [sub_eq_add_neg,v.add,show v.d*(-4) = -4*v.d by ring]
    omega
  obtain ⟨H,hh,w⟩ := (h.ready hv hd ht).unit
  obtain ⟨b,hb,hb',hs,hu⟩ := w.thicken (x := x) le_rfl hh hr
  have hz (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ 2) :
      v.Room (b+2*i) 12 ∧ v.Room (2*(b+2*i)-a) 12 ∧
      v.u a < v.u (b+2*i) ∧ -v.u (b+2*i) ≤ v.u a ∧ v.p a < v.p (b+2*i) ∧
      v.p (b+2*i) < v.p (b+2*i+1) := by
    have := v.mono.monotone (show x-4 ≤ b+2*i by omega)
    have := v.third a (b+2*i)
    exact ⟨h.ready hv hd (by omega),h.ready hv hd (by omega),by omega,by omega,
      he _ (by omega) (by omega),hu _ hi hi'⟩
  obtain ⟨y,hy,hy',hk,he'⟩ := v.synchronize a b (by omega) hz
  exact ⟨y,by omega,by omega,by omega,he'⟩

end Erdos195.Inward.View

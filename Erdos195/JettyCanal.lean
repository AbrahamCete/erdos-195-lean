import Erdos195.JettyGrove
import Erdos195.ReefTicket

/-! # The finite physical reach of a guided comparison

The first line can start in any one of the short meshes. Each later
landing is strictly inside the parent interval. Thus every new physical
mesh is bounded by the initial physical length, even when many blocks
are used. No comparison at a step above the stated ceiling is needed.
-/

namespace Erdos195.Jetty
open Erdos195.Span Reef Flare Tide Swell Direction

set_option exponentiation.threshold 620

structure Dry (p : Ranking) (a : Guide 40) (m : ℤ) : Prop where
  inj : Function.Injective p
  free : FourFree p
  big : 8*Q ≤ m
  still : ∀ (k : ℕ) (x z : ℤ), 0 < z → z ≤ alphabet 40 → a.cost k x ≤ allowance 40 →
    -(2^600)*m ≤ x → 2^k*z ≤ 2^600*m → ¬Desc p x (2^k*z)

variable {a : Guide 40} {p : Ranking} {x y m : ℤ} {v : Beam a}

def Safe (v : Beam a) (m x : ℤ) := -(2^320)*m ≤ v.u x ∧ v.mesh ≤ 2^320*m

def Short (v : Beam a) (m x y : ℤ) := v.u y-v.u x ≤ 2^320*m

theorem upper (hs : Safe v m x) (hi : x-56000*wide 40 ≤ y)
    {t : ℤ} (ht : t ≤ 56000*wide 40) :
    -(2^600)*m ≤ v.u y ∧ v.mesh*t ≤ 2^600*m := by
  have he := v.mesh_pos
  have hl := mul_le_mul_of_nonneg_left (show x-y ≤ 56000*wide 40 by omega) he.le
  rw [←v.sub] at hl
  have hu := mul_le_mul_of_nonneg_left ht he.le
  have hw : 56000*wide 40 = 56000*2^213 := by decide
  rw [hw] at hl hu
  obtain ⟨hl',hu'⟩ := hs
  norm_num at *
  constructor <;> omega

theorem protected_band (h : Dry p a m) (hs : Safe v m x) {H : ℤ}
    (hh : 0 < H) (hw : H ≤ wide 40) :
    Corridor (Earlier (v.q p)) x H := by
  apply v.band_of_clear h.inj h.free _ hh hw
  intro i t hi ht hu
  obtain ⟨h₁,h₂⟩ := upper hs hi hu
  have hz : v.z*t ≤ alphabet 40 :=
    (mul_le_mul v.small hu ht.le (by positivity)).trans (cover_steps 40)
  have he := h.still _ _ _ (mul_pos v.pos ht) hz (v.tollAt i) h₁ (by
    rwa [←mul_assoc (2^v.k) v.z])
  rw [←mul_assoc,←show v.mesh=2^v.k*v.z from rfl] at he
  simpa only [Desc,Beam.q,v.move,show 2*(v.mesh*t)=v.mesh*(2*t) by ring] using he

def Dry.route (h : Dry p a m) : Route a p where
  safe v := Safe v m
  close v := Short v m
  inj := h.inj
  band hs := protected_band h hs
  under := by
    intro v f x r y i d hs hc hy hi
    have := d.left
    have := mul_nonneg (show 0 ≤ d.q by have := d.pos;omega) hi
    constructor
    · rw [d.atPoint]
      exact hs.1.trans (v.mono (by omega))
    rw [d.scale]
    have hq := d.upper.trans (show ratio 40 ≤ reach 40*reach 40 by decide)
    unfold Short at hc
    rw [v.sub] at hc
    exact (mul_le_mul_of_nonneg_left (hq.trans hy.le) v.mesh_pos.le).trans hc
  inside := by
    intro v f x r y i j d hc hi hj
    have := d.left
    have := mul_nonneg (show 0 ≤ d.q by have := d.pos;omega) hi
    unfold Short at *
    rw [d.atPoint,d.atPoint]
    exact (sub_le_sub (v.mono hj) (v.mono (by omega))).trans hc

theorem Dry.purse (h : Dry p a m) : Purse p m := by
  refine ⟨h.inj,h.free,h.big,?_⟩
  rintro r _ hr ⟨k,rfl⟩ hk
  have h₀ : k ≤ 42 := (pow_le_pow_iff_right₀ (by decide : (1:ℤ) < 2)).mp hk
  have h₁ := (a.bound k r).trans h₀
  let v : Beam a := ⟨k,1,r,by decide,by decide,odd_one,h₁.trans (by decide)⟩
  have he : v.mesh = 2^k := by simp [v,Beam.mesh]
  have hw : 8*Q ≤ m := h.big
  have hs : ∀ i ≥ (0:ℤ)-100, Safe v m i := by
    intro i hi
    have hh := v.mono hi
    change r+v.mesh*(0-100) ≤ v.u i at hh
    rw [he] at hh
    refine ⟨?_,?_⟩
    · norm_num [Q] at hr hk hw hh ⊢;omega
    rw [he];norm_num [Q] at hk hw ⊢;omega
  have hc : ∀ i j : ℤ, 0-100 ≤ i → j-i ≤ 16*start*m → Short v m i j := by
    intro i j _ hij
    unfold Short
    rw [v.sub]
    refine (mul_le_mul_of_nonneg_left hij v.mesh_pos.le).trans ?_
    have hm : 0 < m := lt_of_lt_of_le (by decide) hw
    rw [he,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num [Q,start] at hk ⊢;omega) hm.le
  have ht := (h.route.ticket (v := v) (x := 0) rfl (h₁.trans (by decide)) hs hc).short
  have hq : v.q p = lane p r (2^k) := by
    funext j
    unfold Beam.q Beam.u lane
    rw [he]
  rwa [hq,zero_sub] at ht

end Erdos195.Jetty

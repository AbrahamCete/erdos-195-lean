import Erdos195.SwellRace
import Erdos195.TackClamp

/-! # Sampling all axes outside their exceptional rows -/

namespace Erdos195.Swell
open Span Finset

namespace Race
variable {p : Clock} {m i k n t l L z a b : ℤ}

private theorem distance (w : Race p m n t l L) (hi : 0 ≤ i) (hn : i ≤ n)
    (g : Regular p m i) (ha : b*(unit*L)-4*L ≤ i) (hb : i ≤ b*(unit*L)+4*L) :
    2*|wt (early p m i t)-b*(unit*l)| < unit*l := by
  have h₁ := mul_le_mul_of_nonneg_right ha w.size.le
  have h₂ := mul_le_mul_of_nonneg_right hb w.size.le
  rw [sub_mul,mul_assoc,mul_assoc,mul_assoc] at h₁
  rw [add_mul,mul_assoc,mul_assoc,mul_assoc] at h₂
  have hh := w.run hi hn g
  have := mul_pos w.pos w.size
  rw [abs_eq_max_neg]
  apply lt_of_mul_lt_mul_right _ w.pos.le
  rw [mul_assoc,max_mul_of_nonneg _ _ w.pos.le,neg_mul,sub_mul,mul_assoc b,
    mul_right_comm unit,mul_assoc unit]
  unfold unit at *
  omega

private theorem finish (w : Race p m n t l L) (hi : 0 ≤ i) (hn : i ≤ n)
    (g : Regular p m i) (hl : n-rad ≤ i) :
    2*|wt (early p m i t)-4096*(unit*l)| < unit*l := by
  have hh : Pure m Q (early p m n t) := by rw [w.last];exact pure_full _ _
  have hx := w.slope hi hn (g.pure w.mesh le_rfl t) hh
  rw [w.last_wt,sub_mul,add_mul,mul_assoc 125829120] at hx
  have ht := mul_le_mul_of_nonneg_right
    (show n-i ≤ L by have := w.budget;omega) w.size.le
  have hs := mul_le_mul_of_nonneg_right
    ((wt_mono (early_sub p m i t)).trans (wt_row w.arch.pos.le).le) w.pos.le
  rw [←mul_assoc,show 4096*unit=Q by decide,←w.width,abs_of_nonpos
    (sub_nonpos.mpr ((wt_mono (early_sub p m i t)).trans (wt_row w.arch.pos.le).le))]
  have := mul_pos w.pos w.size
  apply lt_of_mul_lt_mul_right _ w.pos.le
  rw [mul_assoc,neg_mul,sub_mul,mul_right_comm unit,mul_assoc unit]
  unfold unit;omega

theorem charts (w : Race p m n t l L) : Charts p m n t (unit*l) (Regular p m) 2 := by
  intro b hb hb'
  have hn := w.low
  have hl := w.budget
  have hc : m = 4096*(unit*l) := by rw [←mul_assoc];exact w.width
  have hs : 0 < unit*l := mul_pos (by decide) w.size
  rcases hb'.eq_or_lt with rfl|hb'
  · obtain ⟨i,hi,hi',g⟩ := w.sweep.clear (n-rad) (by unfold Q rad at *;omega)
    have h₁ : 0 ≤ i := by unfold Q rad at *;omega
    exact ⟨i,g.seat w.arch.inj hc hs h₁ (by omega) hb le_rfl (w.finish h₁ (by omega) g hi)⟩
  have h₀ := mul_pos (by decide : 0 < unit) w.pos
  have h₁ := mul_le_mul_of_nonneg_right (show b ≤ 4095 by omega) h₀.le
  have h₂ := mul_nonneg hb h₀.le
  obtain ⟨i,hi,hi',g⟩ := w.sweep.clear _ h₂
  have hi₀ : 0 ≤ i := by omega
  have hi₁ : i ≤ n := by unfold Q unit rad at *;omega
  have he := w.distance (b := b) hi₀ hi₁ g (by omega) (by omega)
  exact ⟨i,g.seat w.arch.inj hc hs hi₀ hi₁ hb hb'.le he⟩

theorem sample (w : Race p m n t l L) (hz : 0 ≤ z) (hz' : z ≤ rad)
    (ha : -1000 ≤ a) (ha' : a ≤ 1000) (hi : 2048*(unit*L)+z+a*(unit*L)-24 ≤ i)
    (hi' : i ≤ 2048*(unit*L)+z+a*(unit*L)+24) (hg : Regular p m i) :
    0 ≤ i ∧ i ≤ n ∧ (2048+a)*(unit*l)-wt (early p m i t) ≤ 2*(unit*l) ∧
      wt (early p m i t)-(2048+a)*(unit*l) ≤ 2*(unit*l) := by
  have hh := w.low
  have hl := w.budget
  have hp := mul_pos (show 0 < unit by decide) w.pos
  have hn := mul_le_mul_of_nonneg_right ha hp.le
  have hu := mul_le_mul_of_nonneg_right ha' hp.le
  have h₁ : 0 ≤ i := by unfold unit rad at *;omega
  have h₂ : i ≤ n := by unfold unit rad Q at *;omega
  have := w.distance (b := 2048+a) h₁ h₂ hg (by rw [add_mul];omega) (by rw [add_mul];omega)
  rw [abs_eq_max_neg] at this
  have := mul_pos (show 0 < unit by decide) w.size
  omega

theorem impossible (w : Race p m n t l L) : False := by
  have he : 64 ≤ unit*L := by have := w.pos;unfold unit;omega
  obtain ⟨z,hz,hz',hg⟩ := w.sweep.sample (unit*L) he
  exact Tack.Plot.impossible ⟨p,m,n,t,unit*l,2048*(unit*L)+z,unit*L,Regular p m,w.arch,
    w.charts,by rw [←mul_assoc];exact w.width,mul_pos (by decide) w.size,he,
    fun _ _ => w.loss,fun _ _ u h₁ h₂ h₃ g h => w.flow h₁ h₂ h₃ g h u,hg,
    fun a i ha ha' hi hi' => w.sample hz hz' ha ha' hi hi' (hg a i ha ha' hi hi')⟩

end Race

end Erdos195.Swell

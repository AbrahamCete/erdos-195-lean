import Erdos195.SpanStep

/-! # Rectangular restrictions and the gain they inherit -/

namespace Erdos195.Span
open Finset

def zoom (p : Clock) (m d r a : ℤ) : Clock := fun x => p (a*m+(d*x+r))

structure View (m n e k d r a : ℤ) : Prop where
  pitch : Dy d
  width : Dy e
  scale : m = d*e
  low : 0 ≤ r
  high : r < d
  start : 0 ≤ a
  span : 0 ≤ k
  finish : a+k ≤ n

variable {p : Clock} {m n e k d r a t i j x s : ℤ}

theorem View.inside (v : View m n e k d r a) (h : Inside e k x) :
    Inside m n (a*m+(d*x+r)) := by
  obtain ⟨hl,hu⟩ := h
  have hm := v.width.pos
  have hd := v.pitch.pos
  have := v.low
  have := v.high
  have hp := mul_pos hd hm
  rw [← v.scale] at hp
  have ha := mul_nonneg v.start hp.le
  have hb := mul_nonneg hd.le hl
  have hc := mul_le_mul_of_nonneg_left (show x+1 ≤ (k+1)*e by omega) hd.le
  rw [mul_add,mul_one,show d*((k+1)*e) = (k+1)*m by rw [v.scale]; ring] at hc
  have hu' := mul_le_mul_of_nonneg_right v.finish hp.le
  unfold Inside
  rw [add_mul,one_mul] at hc ⊢
  rw [add_mul] at hu'
  omega

theorem View.close (v : View m n e k d r a) (h : Close e k s x) :
    Close m n (a*m+(d*s+r)) (a*m+(d*x+r)) := by
  obtain ⟨ht,hl,hu⟩ := h
  have := mul_le_mul_of_nonneg_left hl v.pitch.pos.le
  have hh := mul_lt_mul_of_pos_left hu v.pitch.pos
  rw [mul_add,show d*(64*e) = 64*m by rw [v.scale];ring] at hh
  exact ⟨v.inside ht,by omega,by omega⟩

private theorem scale_mod {x y m c d r a : ℤ} (hd : 0 < d) :
    (a*m+(d*x+r))%(d*c) = (a*m+(d*y+r))%(d*c) ↔ x%c = y%c := by
  change _ ≡ _ [ZMOD d*c] ↔ _ ≡ _ [ZMOD c]
  rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd,show a*m+(d*y+r)-(a*m+(d*x+r)) = d*(y-x) by ring]
  exact mul_dvd_mul_iff_left hd.ne'

theorem View.board (v : View m n e k d r a) (w : Board p m n) :
    Board (zoom p m d r a) e k where
  width := v.width
  len := v.span
  inj := by
    intro x y he
    exact mul_left_cancel₀ v.pitch.pos.ne' (add_right_cancel (add_left_cancel (w.inj he)))
  free := by
    intro x y z u hx hy hz hu h₁ h₂ h₃ h₄ h₅
    refine w.free (v.inside hx) (v.inside hy) (v.inside hz) (v.inside hu) ?_ ?_ h₃ h₄ h₅
    · rw [show a*m+(d*x+r)+(a*m+(d*z+r)) = 2*(a*m+r)+d*(x+z) by ring,h₁]; ring
    · rw [show a*m+(d*y+r)+(a*m+(d*u+r)) = 2*(a*m+r)+d*(y+u) by ring,h₂]; ring
  glide := by
    intro c x y u z h hc hx hy hu hz ht hv he he' hn hp
    have hs : Mesh m (d*c) :=
      ⟨v.pitch.mul hc.dy,by rw [v.scale];exact mul_dvd_mul_left _ hc.dv⟩
    have := mul_le_mul_of_nonneg_left ht v.pitch.pos.le
    have := mul_le_mul_of_nonneg_left hv v.pitch.pos.le
    exact w.glide hs (v.close hx) (v.close hy) (v.close hu) (v.close hz)
      (by omega) (by omega) ((scale_mod v.pitch.pos).mpr he) ((scale_mod v.pitch.pos).mpr he')
      (fun he => hn ((scale_mod v.pitch.pos).mp he)) hp

theorem zoom_eq (p : Clock) {m e d : ℤ} (h : m = d*e) (r a i x : ℤ) :
    zoom p m d r a (i*e+x) = p ((a+i)*m+(d*x+r)) := by unfold zoom; rw [h];ring_nf

theorem View.limit (v : View m n e k d r a) (p : Clock) (i j t : ℤ) :
    gain (zoom p m d r a) e i j t ≤ gain p m (a+i) (a+j) t := by
  refine wt_map (f := fun x => d*x+r)
    (fun _ _ he => mul_left_cancel₀ v.pitch.pos.ne' (add_right_cancel he)) ?_
  intro x hx
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
  obtain ⟨hr,ht⟩ := mem_early.mp h₁
  rw [mem_new hr,zoom_eq p v.scale] at h₂
  rw [zoom_eq p v.scale] at ht
  have hh := cell_sub _ _ _ (cell_map v.pitch.pos v.low v.high v.scale hr)
  exact mem_sdiff.mpr ⟨mem_early.mpr ⟨hh,ht⟩,(mem_new hh).mpr h₂⟩

end Erdos195.Span

import Erdos195.SpanPace

/-!
# A finite lane board with the time order reversed

The board itself is rectangular, but the only short-step hypotheses
are on its padded progression. No condition is used at the infinite
end of a half-line.
-/

namespace Erdos195.Squall
open Erdos195.Span Direction

abbrev pad : ℤ := 1048576

/-- All short falling threes are absent, and both directions of four
are absent, on the indicated enlarged interval. -/
structure Strip (p : Clock) (m n : ℤ) : Prop where
  width : Dy m
  len : 0 ≤ n
  inj : Function.Injective p
  free : ∀ {a b c e}, -pad*m ≤ a → -pad*m ≤ b → -pad*m ≤ c → -pad*m ≤ e →
    a ≤ (n+1)*m + pad*m → b ≤ (n+1)*m + pad*m →
    c ≤ (n+1)*m + pad*m → e ≤ (n+1)*m + pad*m →
    a+c = 2*b → b+e = 2*c → p a < p b → p b < p c → p c < p e → False
  short : ∀ {a h}, -pad*m ≤ a → a+2*h ≤ (n+1)*m + pad*m →
    0 < h → h ≤ pad*m → p (a+2*h) < p (a+h) → p (a+h) < p a → False

namespace Strip
variable {p : Clock} {m n x g M : ℤ} (w : Strip p m n)

include w

private theorem patch (hx : Inside m n x) (hg : 0 < g) (he : g*M=64*m) :
    Window (fun i j => p (x+g*i) < p (x+g*j)) (-14000*M) (14000*M) := by
  have hm := w.width.pos
  have hold (i : ℤ) (lo : -14000*M ≤ i) (hi : i ≤ 14000*M) :
      -pad*m ≤ x+g*i ∧ x+g*i ≤ (n+1)*m + pad*m := by
    have := mul_le_mul_of_nonneg_left lo hg.le
    have := mul_le_mul_of_nonneg_left hi hg.le
    unfold pad
    unfold Inside at hx
    rw [show g*(-14000*M) = -14000*(g*M) by ring] at *
    rw [show g*(14000*M) = 14000*(g*M) by ring] at *
    omega
  refine ⟨⟨fun h => h.not_gt, fun h f => h.trans f, ?_⟩, ?_, ?_⟩
  · intro i j h
    exact lt_or_gt_of_ne (w.inj.ne (fun e => h (mul_left_cancel₀ hg.ne' (add_left_cancel e))))
  · intro i t lo ht hi h₁ h₂
    have hh := mul_le_mul_of_nonneg_left (show 2*t ≤ 28000*M by omega) hg.le
    rw [show g*(28000*M)=28000*(g*M) by ring,mul_left_comm g] at hh
    have ht' : g*t ≤ pad*m := by unfold pad;omega
    have h := w.short (hold i lo (by omega)).1
      (h := g*t) (by rw [show x+g*i+2*(g*t)=x+g*(i+2*t) by ring]
                     exact (hold _ (by omega) hi).2) (mul_pos hg ht) ht'
    rw [show x+g*i+2*(g*t)=x+g*(i+2*t) by ring,
      show x+g*i+g*t=x+g*(i+t) by ring] at h
    exact h h₁ h₂
  · intro i t lo ht hi h₁ h₂ h₃
    exact w.free (hold i lo (by omega)).1 (hold (i+t) (by omega) (by omega)).1
      (hold (i+2*t) (by omega) (by omega)).1 (hold _ (by omega) hi).1
      (hold i lo (by omega)).2 (hold (i+t) (by omega) (by omega)).2
      (hold (i+2*t) (by omega) (by omega)).2 (hold _ (by omega) hi).2
      (by ring) (by ring) h₁ h₂ h₃

theorem board : Board p m n where
  width := w.width
  len := w.len
  inj := w.inj
  free := by
    intro a b c e ha hb hc he
    have hm := w.width.pos
    unfold Inside at ha hb hc he
    exact w.free (by unfold pad;omega) (by unfold pad;omega)
      (by unfold pad;omega) (by unfold pad;omega) (by unfold pad;omega)
      (by unfold pad;omega) (by unfold pad;omega) (by unfold pad;omega)
  glide := by
    intro d x y u v h hd hx hy hu hv h₁ h₂ hu' hv' hne hr
    obtain ⟨g,i,j,l,gd,hg,hg',hi,hj,hl,hi',hj',hl'⟩ :=
      split_dyadic hd.dy hu' hv' hne
    obtain ⟨M,he⟩ : g ∣ 64*m := by
      obtain ⟨a,rfl⟩ := gd
      obtain ⟨b,hb⟩ := hd.dy
      rw [hb] at hg'
      have hab := (pow_le_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp hg'
      exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ hab)
        (show 2^b ∣ m by rw [←hb];exact hd.dv)) _
    have hM : 0 < M := pos_of_mul_pos_right
      (he ▸ (mul_pos (by decide : (0:ℤ)<64) w.width.pos)) hg.le
    obtain ⟨e,A,he₁,he₂,hn,hs⟩ := local_sandwich (w.patch hx.1 hg he.symm) hM le_rfl le_rfl
    have fit (a t : ℤ) (ha : Close m n h a) (ht : a=x+g*t) : -M ≤ t ∧ t ≤ M := by
      have := ha.2
      have := hx.2
      exact ⟨le_of_mul_le_mul_left (by rw [mul_neg];omega) hg,le_of_mul_le_mul_left (by omega) hg⟩
    obtain ⟨bi,bi'⟩ := fit _ _ hy hi
    obtain ⟨bj,bj'⟩ := fit _ _ hu hj
    obtain ⟨bl,bl'⟩ := fit _ _ hv hl
    have hj₀ : j ≤ 0 := le_of_mul_le_mul_left (by rw [mul_zero];omega) hg
    have hil : i ≤ l := le_of_mul_le_mul_left (by omega) hg
    rw [hi] at hr
    rw [hj,hl]
    by_cases hz : e = 0
    · have h₀ := hs 0 i (by omega) (by omega) bi bi' (by omega) (by omega)
      simp only [mul_zero,add_zero] at h₀
      exact (hs j l bj bj' bl bl' (by omega) (by omega)).mpr (hn _ _ hj₀ (h₀.mp hr))
    have h₀ := hs i 0 bi bi' (by omega) (by omega) (by omega) (by omega)
    simp only [mul_zero,add_zero] at h₀
    have hn' := w.inj.ne (show x+g*j ≠ x+g*l from
      fun e => (show j ≠ l by omega) (mul_left_cancel₀ hg.ne' (add_left_cancel e)))
    exact (lt_or_gt_of_ne hn').resolve_right fun ha =>
      hr.not_gt (h₀.mpr (hn _ _ hil ((hs l j bl bl' bj bj' (by omega) (by omega)).mp ha)))

end Strip

end Erdos195.Squall

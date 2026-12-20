import Erdos195.PaletteMoment
import Erdos195.PaletteTree

/-!
# Failure of the reflection test forces a whole packet of inversions

Use the first visit in each class beyond a common barrier.  The same
ranking of classes is used in the two applications of four-avoidance.
-/

namespace Erdos195.Palette

def length (m : ℤ) (w : ℕ) : ℤ := 2*m+2*(m*w)+w

structure Board (p : ℕ → ℕ) (f : ℤ → ℕ) (m B : ℤ) (w : ℕ) : Prop where
  inj : Function.Injective p
  free : Escape.Forward p
  pos : 0 < m
  per : Period m f
  high : 2*length m w < B
  early : ∀ a b : ℤ, 0 ≤ a → a ≤ length m w → B ≤ 2*b → stamp p a < stamp p b

variable {p : ℕ → ℕ} {f : ℤ → ℕ} {m B u v : ℤ} {w : ℕ}

theorem Board.level (g : Board p f m B w) : 0 ≤ B ∧ 2*(w:ℤ) < B := by
  have hw := mul_nonneg g.pos.le (show 0 ≤ (w:ℤ) by omega)
  have := g.high
  have := g.pos
  unfold length at *
  omega

theorem Board.half (g : Board p f m B w) (s : Station p m B)
    (e : s.rank u ≤ s.rank v) (bad : f (2*u-v) < f u) : Half f p m w := by
  let c := s.hub u
  let a := (3*c-2*v)%(2*m)
  let z := (3*c-2*v)/(2*m)
  have hm := g.pos
  have ha : 0 ≤ a := Int.emod_nonneg _ (by omega)
  have hh : a < 2*m := Int.emod_lt_of_pos _ (by omega)
  have hq : a+2*m*z = 3*c-2*v := Int.emod_add_mul_ediv _ _
  have hc : B ≤ c := s.large u
  refine ⟨c,a,ha,hh,fun i hi => ?_⟩
  let d := v+m*(z-i)
  let b := 2*c-d
  have he : a+2*m*i+c = 2*b := by
    unfold b d
    rw [mul_assoc] at hq
    rw [mul_assoc,mul_sub m z (i:ℤ)]
    omega
  have hi' := mul_le_mul_of_nonneg_left (show (i:ℤ) ≤ w by omega) hm.le
  have hw := mul_nonneg hm.le (show 0 ≤ (i:ℤ) by omega)
  have hj : 0 ≤ a+2*m*i ∧ a+2*m*i ≤ length m w := by
    unfold length
    rw [mul_assoc]
    omega
  have hg := g.high
  have ht := g.level
  have hb : a+2*m*i < b := by omega
  have hv : c < d := by unfold b at he; omega
  have hcd : stamp p c < stamp p d := s.earlier g.inj ht.1 e hv ⟨z-i,by unfold d; ring⟩
  obtain ⟨r,hr⟩ := s.congr u
  change c-u = m*r at hr
  have hf : f b < f c := by
    rw [g.per b (2*u-v) ⟨2*r-(z-i),?_⟩,g.per c u ⟨r,hr⟩]
    · exact bad
    unfold b d
    rw [mul_sub m (2*r),mul_left_comm m 2 r]
    omega
  refine ⟨b,by omega,hb,he,hf,?_⟩
  rcases lt_trichotomy (stamp p c) (stamp p b) with h|h|h
  · exact h
  · have := g.inj h
    omega
  exact (impossible g.free hj.1 hb (by omega) (by unfold b; omega)
    (g.early _ _ hj.1 hj.2 (by omega)) h hcd).elim

theorem Board.third (g : Board p f m B w) (s : Station p m B)
    (e : s.rank u ≤ s.rank v) (bad : f v < f (2*v-u)) : Third f p m w := by
  let b := s.hub u
  let a := (2*b-v)%m
  let z := (2*b-v)/m
  have hm := g.pos
  have ha : 0 ≤ a := Int.emod_nonneg _ hm.ne'
  have hh : a < m := Int.emod_lt_of_pos _ hm
  have hq : a+m*z = 2*b-v := Int.emod_add_mul_ediv _ _
  have hb : B ≤ b := s.large u
  have ht := g.level
  refine ⟨b,a,ha,hh,by omega,fun i hi => ?_⟩
  let c := 2*b-(a+m*i)
  let d := 2*c-b
  have hi' := mul_le_mul_of_nonneg_left (show (i:ℤ) ≤ w by omega) hm.le
  have hw := mul_nonneg hm.le (show 0 ≤ (i:ℤ) by omega)
  have hj : 0 ≤ a+m*i ∧ a+m*i ≤ length m w := by unfold length; omega
  have hg := g.high
  have he : a+m*i < b := by omega
  have hc : b < c := by unfold c; omega
  have hd : c < d := by unfold d; omega
  have hv : c-v = m*(z-i) := by unfold c; rw [mul_sub]; omega
  have hbc : stamp p b < stamp p c := s.earlier g.inj ht.1 e hc ⟨z-i,hv⟩
  obtain ⟨r,hr⟩ := s.congr u
  change b-u = m*r at hr
  have hf : f c < f d := by
    rw [g.per c v ⟨z-i,hv⟩,g.per d (2*v-u) ⟨2*(z-i)-r,?_⟩]
    · exact bad
    unfold d
    rw [mul_sub m (2*(z-i)),mul_left_comm m 2 (z-i)]
    omega
  refine ⟨c,d,he,rfl,rfl,hf,?_⟩
  rcases lt_trichotomy (stamp p d) (stamp p c) with h|h|h
  · exact h
  · have := g.inj h
    omega
  exact (impossible g.free hj.1 he rfl rfl (g.early _ _ hj.1 hj.2 (by omega)) hbc h).elim

end Erdos195.Palette

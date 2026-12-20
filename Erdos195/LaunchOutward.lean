import Erdos195.RelayFees
import Erdos195.OutwardRow

/-!
# Descending among outward anchors

Use reverse time as the order. A unit ascent at high enough altitude
forces another ascent at a later point and twice or four times the
mesh, whose first point occurred strictly earlier in real time.
-/

namespace Erdos195.Outward

open Direction Inward

variable {R : RelationZ} {u : ℤ → ℤ} {d V J A : ℤ} {K : ℕ}

private theorem land (w : Corridor R 0 J) (ha : 0 ≤ A) :
    ∃ i : ℤ, A ≤ i ∧ i ≤ A+2 ∧ i%2 = A%2 ∧ R (i-2) i := by
  have hh := w.pos
  rcases (w.patch A ha).either (a := A-2) (by omega) (by decide : (0:ℤ)<2)
    (by omega) with h|h
  · exact ⟨A,by omega,by omega,rfl,by rwa [show A-2+2 = A by omega] at h⟩
  exact ⟨A+2,by omega,by omega,by omega,by
    rw [show A-2+2 = A by omega,show A-2+2*2 = A+2 by omega] at h
    rwa [show A+2-2 = A by omega]⟩

/-- Two incoming edges produce two genuinely earlier possible launches. -/
theorem launch (s : Screen R u d V K 2)
    (ht : 2*V ≤ u 0) (hc : fee K 2*d ≤ u 0) (hr : R 0 1) :
    ∃ i g : ℤ, 2*V ≤ u i ∧ fee K 2*(d*g) ≤ u i ∧ (g = 2 ∨ g = 4) ∧
      R 0 i ∧ R i (i+g) := by
  have hh := Screen.fee_pos K (by decide : (0:ℤ) ≤ 2)
  have w := s.ground ht (by decide : (0:ℤ) ≤ 2) le_rfl hc
  have hs := Screen.strip_big K (by decide : (0:ℤ) ≤ 2)
  have hd := s.step
  let a := 4*fee K 2 + 1
  have ha : 0 < a ∧ a%2 = 1 := by unfold a; omega
  obtain ⟨i,hi,hu,ho,hr₁⟩ := land w ha.1.le
  obtain ⟨j,hj,hv,he,hr₂⟩ := land w (by omega : 0 ≤ i+2)
  have link (b : ℤ) (hb : a ≤ b) (hb' : b ≤ a+6) (he : b%2 = 1)
      (hl : R (b-2) b) : R 0 b := by
    have hu' := mul_le_mul_of_nonneg_right
      (show b ≤ 15*fee K 2 by unfold a at hb'; omega) hd.le
    rw [mul_comm b,mul_assoc] at hu'
    have h₁ := s.add 0 b
    rw [zero_add] at h₁
    exact Relay.arriving w (s.deck ht le_rfl hc (by decide : (0:ℤ) < 2)
      (by decide) (y := b) (by omega)) (show span K = 2^(29+Nat.log 2 (K+1)) from rfl) (span_min K)
      (by omega) (by omega) (by decide) (by decide) (by omega) hr hl
  have hx := link i hi (by omega) (by omega) hr₁
  have hy := link j (by omega) (by omega) (by omega) hr₂
  let g := j-i
  have hg : g = 2 ∨ g = 4 := by unfold g; omega
  have ready (b : ℤ) (hb : a ≤ b) : 2*V ≤ u b ∧ fee K 2*(d*g) ≤ u b := by
    have h₁ := s.add 0 b
    rw [zero_add] at h₁
    have h₂ := mul_le_mul_of_nonneg_left
      (show fee K 2*g ≤ b from by unfold a at hb; rcases hg with h|h <;> rw [h] <;> omega)
      hd.le
    rw [show d*(fee K 2*g) = fee K 2*(d*g) by ring] at h₂
    have hv := s.pos
    have hu' := mul_pos hd (show 0 < b by omega)
    omega
  rcases (w.patch i (by omega)).either (a := i) (by omega) (by omega : 0 < g)
    (by omega) with h|h
  · exact ⟨i,g,(ready i hi).1,(ready i hi).2,hg,hx,h⟩
  rw [show i+g = j by unfold g; omega,show i+2*g = j+g by unfold g; omega] at h
  exact ⟨j,g,(ready j (by omega)).1,(ready j (by omega)).2,hg,hy,h⟩

end Erdos195.Outward

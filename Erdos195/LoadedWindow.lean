import Erdos195.CornerSlots
import Erdos195.LineSelect

/-!
# Directional intervals with a preceding block

A rising triple whose preceding term falls to the left of the interval
is forbidden. This extra condition is automatic in the last wing of
a four-free three-block order, as long as that term lies in its domain.
-/

namespace Erdos195.Direction

structure Loaded (R : RelationZ) (L H : ℤ) : Prop extends Window R L H where
  start : ∀ a d : ℤ, L ≤ a → 0 < d → a+2*d ≤ H → a-d < L →
    R a (a+d) → R (a+d) (a+2*d) → False

namespace Loaded

open Corner

variable {R : RelationZ} {L H A B x y m q : ℤ}

/-- The left boundary of the sublattice must be rounded inward exactly. -/
theorem affine (w : Loaded R L H) (x : ℤ) (hq : 0 < q)
    (hl : L ≤ x+q*A) (hu : x+q*B ≤ H) (he : x+q*(A-1) < L) :
    Loaded (fun i j => R (x+q*i) (x+q*j)) A B := by
  refine ⟨w.toWindow.affine x hq hl hu,?_⟩
  intro a d ha hd ha' hp
  have hh := mul_le_mul_of_nonneg_left (show a-d ≤ A-1 by omega) hq.le
  have hl' := mul_le_mul_of_nonneg_left ha hq.le
  have hu' := mul_le_mul_of_nonneg_left ha' hq.le
  rw [mul_sub] at hh
  rw [show q*(a+2*d) = q*a+2*(q*d) by ring] at hu'
  convert w.start (x+q*a) (q*d) (by omega) (by positivity) (by omega) (by omega)
    using 1 <;> ring_nf

/-- A contested midpoint. The earlier and later neighbours need not
coincide with either of the two ends of the progression. -/
private theorem midpoint (w : Loaded R L H) (hl : L+width ≤ x) (hu : y+width ≤ H)
    (ha : 3*x-y < 2*L) (he : 2*m = x+y) (hp : (m-x)%2 = 1)
    (hs : R x (x+1)) (ht : R (y-1) y)
    {a b : ℤ} (h₁ : R a m) (h₂ : R m b)
    (ea : (a-m)%2 = 0) (eb : (b-m)%2 = 0)
    (da : |a-m| ≤ 8) (db : |b-m| ≤ 8) : False := by
  have hh := wide
  have ca : 4* |a-m| *Tunnel.pad ≤ width := by unfold width Tunnel.pad; omega
  have cb : 4* |b-m| *Tunnel.pad ≤ width := by unfold width Tunnel.pad; omega
  have hi := Tunnel.chord w.toWindow (x := x) (y := m) (z := a)
    (by decide : (0:ℤ) < 1) (by omega : 0 < m-x) hp
    (by omega) ea (by omega) (by omega) (by omega) hs h₁
  have hj := Tunnel.reverse_chord w.toWindow (x := m) (y := y) (z := b)
    (by decide : (0:ℤ) < 1) (by omega : 0 < y-m) (by omega)
    (by omega) eb (by omega) (by omega) (by omega) h₂ ht
  have h := w.start x (m-x) (by omega) (by omega) (by omega) (by omega)
  rw [show x+(m-x) = m by omega,show x+2*(m-x) = y by omega] at h
  exact h hi hj

/-- Move either end by multiples of four, so the five possible
midpoints all have the same parity. -/
theorem incompatible (w : Loaded R L H) {f g : ℤ → ℤ}
    (h : ∀ i : ℤ, 0 ≤ i → i ≤ 4 →
      L+width ≤ f i ∧ g i+width ≤ H ∧ 3*f i-g i < 2*L ∧
      2*(m+2*i) = f i+g i ∧ (m+2*i-f i)%2 = 1 ∧ R (f i) (f i+1) ∧ R (g i-1) (g i)) :
    False := by
  have inj : Function.Injective (fun i : ℤ => m+2*i) := by intro i j; dsimp; omega
  obtain ⟨i,hi,hu,⟨j,hj,hj',ha⟩,⟨k,hk,hk',hb⟩⟩ :=
    w.toLine.two w.toLine.rev inj inj
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h i hi hu
  dsimp only at ha hb
  exact w.midpoint h₁ h₂ h₃ h₄ h₅ h₆ h₇ ha hb (by omega) (by omega)
    (abs_le.mpr ⟨by omega,by omega⟩) (abs_le.mpr ⟨by omega,by omega⟩)

end Loaded
end Erdos195.Direction

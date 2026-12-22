import Erdos195.SquallPulse

/-! # Removing a short boundary strip without losing the pulse -/

namespace Erdos195.Squall

variable {p : Ranking} {X Y B T : ℕ}

theorem tested (p : Ranking) (T : ℕ) (hx : 0 < X) (hb : 0 < B) :
    mass p blank T (2*X) + 256/B < mass p blank T X ↔
      count (tick p blank T) (4*X) (4*X)*B+1024*X < 2*count (tick p blank T) (2*X) (2*X)*B := by
  unfold mass
  rw [show 2*(2*X)=4*X by omega,Nat.cast_mul (α := ℝ) 2,Nat.cast_ofNat]
  field_simp
  norm_cast
  constructor <;> intro h <;> linarith

private theorem left (f : ℕ → ℕ) (h : ∀ i, f i ≤ 1) (he : Y ≤ X) :
    count f (2*X) (2*X) ≤ count f (2*Y) (2*Y) + 4*(X-Y) := by
  have hh := count.add f (2*Y) (2*X-2*Y) (2*X)
  rw [show 2*Y+(2*X-2*Y)=2*X by omega,
    show 2*X-2*Y+2*X=2*Y+4*(X-Y) by omega,count.add] at hh
  have := count.unit h (2*Y+2*Y) (4*(X-Y))
  omega

private theorem right (f : ℕ → ℕ) (h : ∀ i, f i ≤ 1) (he : Y ≤ X) :
    count f (4*Y) (4*Y) ≤ count f (4*X) (4*X) + 4*(X-Y) := by
  have hh := count.move h (4*Y) (4*Y) (4*(X-Y))
  rw [show 4*Y+4*(X-Y)=4*X by omega] at hh
  have := count.grow f (4*X) (show 4*Y ≤ 4*X by omega)
  omega

theorem trimmed (ht : mass p blank T (2*X) + 256/B < mass p blank T X)
    (hy : 0 < Y) (he : Y ≤ X) (hb : 0 < B) (hu : B*(X-Y) ≤ X) :
    mass p blank T (2*Y) + 256/↑(2*B:ℕ) < mass p blank T Y := by
  have hh := (tested p T (hy.trans_le he) hb).mp ht
  have h₀ (i : ℕ) : tick p blank T i ≤ 1 := tick_le
  have h₁ := Nat.mul_le_mul_right B (left _ h₀ he)
  have h₂ := Nat.mul_le_mul_right B (right _ h₀ he)
  apply (tested p T hy (by positivity : 0 < 2*B)).mpr
  linarith only [h₁,h₂,hu,hh,hy,he]

theorem Pulse.trim (h : Pulse p X B) (hy : 0 < Y) (he : Y ≤ X) (hb : 0 < B)
    (hu : B*(X-Y) ≤ X) : Pulse p Y (2*B) := by
  obtain ⟨T,ht⟩ := h
  exact ⟨T,trimmed ht hy he hb hu⟩

end Erdos195.Squall

import Erdos195.Conveyor
import Mathlib.Data.Int.ModEq

/-! # The row experiment

A board uses a local four-point rule on comparisons and excludes both
orientations of a four-term progression on the entire board. No preference
of lanes is specified, even from one row to the next.
-/

namespace Erdos195.Span

abbrev Clock := ℤ → ℤ

def Dy (d : ℤ) := ∃ k : ℕ, d = 2^k

theorem Dy.pos {d : ℤ} (h : Dy d) : 0 < d := by
  obtain ⟨k,rfl⟩ := h
  positivity

theorem Dy.mul {d e : ℤ} (h : Dy d) (g : Dy e) : Dy (d*e) := by
  obtain ⟨k,rfl⟩ := h
  obtain ⟨l,rfl⟩ := g
  exact ⟨k+l,(pow_add _ _ _).symm⟩

structure Mesh (m d : ℤ) : Prop where
  dy : Dy d
  dv : d ∣ m

def Inside (m n a : ℤ) : Prop := 0 ≤ a ∧ a < (n+1)*m

def Close (m n h a : ℤ) : Prop := Inside m n a ∧ h ≤ a ∧ a < h+64*m

structure Board (p : Clock) (m n : ℤ) : Prop where
  width : Dy m
  len : 0 ≤ n
  inj : Function.Injective p
  free : ∀ {a b c e}, Inside m n a → Inside m n b → Inside m n c → Inside m n e →
    a+c = 2*b → b+e = 2*c → p a < p b → p b < p c → p c < p e → False
  glide : ∀ {d x y u v h}, Mesh m d →
    Close m n h x → Close m n h y → Close m n h u → Close m n h v →
    u ≤ x → y ≤ v → u%d = x%d → v%d = y%d → x%d ≠ y%d →
    p x < p y → p u < p v

variable {p : Clock} {m n i x y d h : ℤ}

theorem offset (hd : d ∣ m) : (i*m+x)%d = x%d := by
  obtain ⟨u,rfl⟩ := hd
  rw [show i*(d*u)+x = x+d*(i*u) by ring,Int.add_mul_emod_self_left]

theorem same_lane (hd : d ∣ m) : (i*m+x)%d = y%d ↔ x%d = y%d := by
  rw [offset hd]

theorem Board.pos (b : Board p m n) : 0 < m := b.width.pos

theorem in_row (hm : 0 < m) (hi : 0 ≤ i) (hi' : i ≤ n)
    (hx : 0 ≤ x) (hx' : x < m) : Inside m n (i*m+x) := by
  have := mul_nonneg hi hm.le
  have := mul_le_mul_of_nonneg_right hi' hm.le
  unfold Inside; rw [add_mul,one_mul]; omega

theorem by_row (hm : 0 < m) (hi : 0 ≤ i) (hi' : i ≤ n)
    (hx : 0 ≤ x) (hx' : x < m) (hh : h ≤ i*m) (hh' : i*m ≤ h+63*m) :
    Close m n h (i*m+x) :=
  ⟨in_row hm hi hi' hx hx',by omega,by omega⟩

end Erdos195.Span

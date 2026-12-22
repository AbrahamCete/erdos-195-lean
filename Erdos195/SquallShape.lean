import Erdos195.SquallRainbow

/-! # A concrete strict sub-root regime -/

namespace Erdos195.Squall

/-- B is the reciprocal drop; M and N are the desired quarter-power
and small positive power. -/
structure Shape (X k B M N : ℕ) : Prop where
  pos : 0 < B
  zoom : 0 < M
  price : 2^99 * B ≤ N
  log : 32*(k+4) ≤ N
  slab : M^4 ≤ X
  fringe : N^(8*deg) ≤ X

variable {X k B M N t : ℕ}

namespace Shape
variable (h : Shape X k B M N)
include h

theorem size : 0 < N := by have := h.log;omega

theorem mesh : 0 < N^2 := pow_pos h.size _

theorem room : Room X M (2*N^2) B := by
  have hn := h.size
  have hc := h.price
  have he : 2^98*(2*N^2)*B^3 ≤ N^6 := by
    calc
      _ = 2^99*B*N^2*B^2 := by ring
      _ ≤ N*N^2*N^2 := by gcongr;omega
      _ = N^5 := by ring
      _ ≤ N^6 := Nat.pow_le_pow_right hn (by decide)
  unfold Room
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  calc
    _ ≤ (N^6*M^2)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ he) _
    _ = N^12*M^4 := by ring
    _ ≤ X^2 := by
      have hh := (Nat.pow_le_pow_right hn (by decide : 12 ≤ 8*deg)).trans h.fringe
      rw [sq X]
      exact Nat.mul_le_mul hh h.slab

theorem height (v : Short X M (4*N^2*B) t) :
    t^deg ≤ X^(num+5) := by
  have hn := h.size
  have hb := h.pos
  have he : 2^45*(4*N^2*B) ≤ N^3 := by
    rw [show 2^45*(4*N^2*B)=2^47*B*N^2 by ring, pow_succ' N 2]
    have := h.price
    exact Nat.mul_le_mul_right _ (by omega)
  have hc : (2^45)^deg*(4*N^2*B)^(deg-num) ≤ (N^3)^deg := by
    apply le_trans _ (Nat.pow_le_pow_left he deg)
    rw [mul_pow (2^45)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (Nat.sub_le ..))
  apply le_trans v
  calc
    _ = ((2^45)^deg*(4*N^2*B)^(deg-num)*M^18)*X^num := mul_right_comm ..
    _ ≤ ((N^3)^deg*M^18)*X^num := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    _ ≤ _ := by
      rw [pow_add,mul_comm (X^num)]
      apply Nat.mul_le_mul_right
      apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
      rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,
        show 3*(deg*2)=6*deg by omega,show 18*2=4*9 by decide,pow_mul M 4]
      have hN := (Nat.pow_le_pow_right hn (by omega : 6*deg ≤ 8*deg)).trans h.fringe
      exact (Nat.mul_le_mul hN (Nat.pow_le_pow_left h.slab 9)).trans
        (by rw [←pow_succ',←pow_mul])

theorem allows : Allows X M (N^2) B X := by
  intro q hq
  have hx : 0 < X := (pow_pos h.zoom _).trans_le h.slab
  have he := (h.height hq).trans (Nat.pow_le_pow_right hx (by decide : num+5 ≤ deg))
  have hg := (Nat.pow_le_pow_iff_left (by decide : deg ≠ 0)).mp he
  exact (Nat.le_mul_of_pos_left _ h.mesh).trans hg

end Shape

end Erdos195.Squall

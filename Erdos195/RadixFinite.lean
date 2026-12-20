import Erdos195.RadixLift

/-!
# Finite data for a radix lift

Store both the permutation and its inverse in base `2*R*L`, and a
permutation of the `L` lanes in base `L`. All digits are least significant
first. Decoding the inverse lets the kernel check injectivity in linear
rather than quadratic many lookups.
-/

namespace Erdos195.Radix
open Mantissa

structure Packet where
  R : ℕ
  L : ℕ
  ranks : ℕ
  points : ℕ
  lanes : ℕ

namespace Packet

def unpack (w m i : ℕ) := w / m^i % m

def data (P : Packet) : Data where
  R := P.R
  L := P.L
  base x := unpack P.ranks (2*(P.R*P.L)) (x+↑(P.R*P.L)).toNat
  lane x := unpack P.lanes P.L (x%P.L).toNat

abbrev Core (P : Packet) : Prop :=
  ∀ i : Fin (2*(P.R*P.L)),
    let r := unpack P.ranks (2*(P.R*P.L)) i.val
    unpack P.points (2*(P.R*P.L)) r = i.val ∧
    (r < 2*P.R ↔ P.R*P.L-P.R ≤ i.val ∧ i.val < P.R*P.L+P.R)

abbrev Cycle (P : Packet) : Prop :=
  ∀ i j : Fin P.L,
    let x := (i.val:ℤ)
    let h := (j.val:ℤ)
    (P.data.lane x = P.data.lane h ↔ x = h) ∧
    (h ≠ 0 → (P.data.lane x < P.data.lane (x+h) ↔
      P.data.lane (x+2*h) < P.data.lane (x+h)))

variable (P : Packet)

theorem one : P.data.radius 1 = P.R*P.L := by simp [data, Data.radius]
theorem zero : P.data.radius 0 = P.R := by simp [data, Data.radius]

private theorem at_point (hr : 0 < P.R) (hl : 4 ≤ P.L) (hc : P.Core) {x : ℤ}
    (hx : mag x < P.data.radius 1) :
    unpack P.points (2*(P.R*P.L)) (P.data.base x) = (x+↑(P.R*P.L)).toNat ∧
    (P.data.base x < P.data.limit 0 ↔ mag x < P.data.radius 0) := by
  rw [P.one, mag_lt] at hx
  have hh := hc ⟨(x+↑(P.R*P.L)).toNat, by omega⟩
  have hu : P.R ≤ P.R*P.L := le_mul_of_one_le_right hr.le (by omega)
  rw [Data.limit, P.zero, mag_lt]
  unfold data
  dsimp only at hh ⊢
  omega

theorem valid (hr : 0 < P.R) (hl : 4 ≤ P.L) (hc : P.Core) (hy : P.Cycle) :
    P.data.Valid := by
  have hp : 0 < P.L := by omega
  have hpl : (0:ℤ) < P.L := by omega
  have repr (x : ℤ) : ∃ i : Fin P.L, x%P.L = (i.val:ℤ) := by
    have hu := Int.emod_lt_of_pos x hpl
    have hn := Int.emod_nonneg x hpl.ne'
    exact ⟨⟨(x%P.L).toNat, by omega⟩, by dsimp; omega⟩
  have eqmod (x y : ℤ) (he : x%P.L = y%P.L) : P.data.lane x = P.data.lane y := by
    simp only [data, he]
  have low (i : Fin P.L) : (i.val:ℤ)%P.L = (i.val:ℤ) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  refine ⟨hr, hl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    rw [Data.limit, P.one]
    exact Nat.mod_lt _ (by positivity)
  · exact fun _ hx => (P.at_point hr hl hc hx).2
  · intro x y hx hy he
    have ha := (P.at_point hr hl hc hx).1
    have hb := (P.at_point hr hl hc hy).1
    rw [he] at ha
    rw [P.one, mag_lt] at hx hy
    omega
  · intro x
    exact Nat.mod_lt _ hp
  · intro x y
    obtain ⟨i, hi⟩ := repr x
    obtain ⟨j, hj⟩ := repr y
    change P.data.lane x = P.data.lane y ↔ x%P.L = y%P.L
    rw [eqmod x _ (hi.trans (low i).symm), eqmod y _ (hj.trans (low j).symm), hi, hj]
    exact (hy i j).1
  · intro x h hn
    obtain ⟨i, hi⟩ := repr x
    obtain ⟨j, hj⟩ := repr h
    change h % P.L ≠ 0 at hn
    have ha : (x+h)%P.L = ((i.val:ℤ)+j.val)%P.L := by rw [Int.add_emod, hi, hj]
    have hb : (x+2*h)%P.L = ((i.val:ℤ)+2*j.val)%P.L := by
      conv_lhs => rw [Int.add_emod, Int.mul_emod, hi, hj]
      conv_rhs => rw [Int.add_emod, Int.mul_emod, low i, low j]
    rw [eqmod x _ (hi.trans (low i).symm), eqmod _ _ ha, eqmod _ _ hb]
    exact (hy i j).2 (by omega)

end Packet
end Erdos195.Radix

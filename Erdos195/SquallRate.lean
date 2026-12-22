import Erdos195.SpanPace

/-! # Choosing the row size and the transfer budget -/

namespace Erdos195.Squall
open Erdos195.Span

def deg : ℕ := 32*threshold
def num : ℕ := 16*threshold-9

/-- An integral sub-square-root condition on the physical step. -/
def Fast (X d B t : ℕ) :=
  t^deg ≤ (2^42)^deg * (d*B)^(deg-num) * X^num

/-- The mesh and the requested inverse price must fit in the octave. -/
def Fits (X d B : ℕ) := 2^92*d*B^3 ≤ X

abbrev w : ℕ := 262144
abbrev u : ℕ := 262206

structure Deal (X d B : ℕ) (Q : ℕ := B) where
  m : ℕ
  k : ℕ
  width : Dy m
  mesh : 0 < d
  pos : 0 < B
  room : 1048576*(d*m)*Q ≤ X
  gap : 8*X ≤ (d*m)*u^k
  price : B*w^k ≤ m
  step : Fast X d B (1048576*(d*m))

variable {X d B t v j e Q : ℕ}

theorem Fast.mono (h : Fast X d B t) (ht : v ≤ t) : Fast X d B v :=
  (Nat.pow_le_pow_left ht deg).trans h

theorem Fast.mesh (h : Fast X d B t) (hd : d ≤ e) : Fast X e B t := by
  unfold Fast at *
  apply h.trans
  gcongr

theorem Fast.price (h : Fast X d B t) (hb : B ≤ e) : Fast X d e t := by
  unfold Fast at *
  apply h.trans
  gcongr

private theorem scale (hv : v*(w*u)^j ≤ 8*X) :
    (1048576*(v*w^(j+1)))^deg ≤ (2^41)^deg*v^(deg-num)*X^num := by
  have hh : w^deg ≤ (w*u)^num := by
    have := saving (K := threshold) le_rfl
    change (↑w:ℤ)^deg ≤ ((↑w:ℤ)*u)^num at this
    exact_mod_cast this
  have pc := Nat.pow_le_pow_left hh j
  rw [←pow_mul,←pow_mul,mul_comm deg,mul_comm num,pow_mul,pow_mul] at pc
  have va : num ≤ deg := by decide
  calc
    _ = (1048576*w)^deg*v^(deg-num)*(v^num*(w^j)^deg) := by
      rw [←mul_assoc,←mul_assoc, mul_assoc ((1048576*w)^deg) (v^(deg-num)),
        ←pow_add,Nat.sub_add_cancel va,pow_succ w,←mul_pow,←mul_pow]
      congr 1;ring
    _ ≤ (1048576*w)^deg*v^(deg-num)*(v^num*((w*u)^j)^num) := by gcongr
    _ ≤ (1048576*w)^deg*v^(deg-num)*(8*X)^num := by
      rw [←mul_pow v]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv num)
    _ ≤ (1048576*w)^deg*v^(deg-num)*(8^deg*X^num) := by
      rw [mul_pow 8];gcongr
    _ = _ := by
      rw [show (2:ℕ)^41=1048576*w*8 by decide,mul_pow (1048576*w) 8]
      have key (a b c d : ℕ) : a*b*(c*d) = a*c*b*d := by ring
      rw [key]

private theorem fit (hv : v*(w*u)^j ≤ 8*X) (hf : 2^92*d*B*Q^2 ≤ X)
    (he : v ≤ 2*(d*B)) :
    1048576*(v*w^(j+1))*Q ≤ X := by
  have hs : (w^j)^2 ≤ (w*u)^j := by
    rw [←pow_mul,mul_comm j,pow_mul]
    exact Nat.pow_le_pow_left (by decide) j
  have hg : v*(w^j)^2 ≤ 8*X := (Nat.mul_le_mul_left v hs).trans hv
  have ha : 1048576^2*w^2*8*v*Q^2 ≤ X :=
    calc
      _ ≤ 1048576^2*w^2*8*(2*(d*B))*Q^2 := by gcongr
      _ = 2^80*d*B*Q^2 := by unfold w; ring
      _ ≤ 2^92*d*B*Q^2 := by gcongr;decide
      _ ≤ X := hf
  suffices hh : (1048576*(v*w^(j+1))*Q)^2 ≤ X^2 from
    (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp hh
  calc
    _ = (1048576^2*w^2*v*Q^2)*(v*(w^j)^2) := by rw [pow_succ w];ring
    _ ≤ (1048576^2*w^2*v*Q^2)*(8*X) := by gcongr
    _ = (1048576^2*w^2*8*v*Q^2)*X := by ring
    _ ≤ X^2 := by rw [sq X];exact Nat.mul_le_mul_right _ ha

theorem plan (hd : 0 < d) (hb : 0 < B) (hq : 0 < Q)
    (hf : 2^92*d*B*Q^2 ≤ X) : Nonempty (Deal X d B Q) := by
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hf
  obtain ⟨i,hi,hu⟩ := dyadic (show 0 < (B:ℤ) by omega)
  let e := 2^i
  have he : B ≤ e := by exact_mod_cast hi
  have he' : e ≤ 2*B := by exact_mod_cast hu
  let v := d*e
  have hv : v ≤ 2*(d*B) := by
    unfold v
    rw [mul_left_comm 2]
    gcongr
  have hf' : d*B ≤ X := by
    refine le_trans ?_ hf
    exact (Nat.mul_le_mul_right B (by omega)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have he₀ : ∃ k : ℕ, 8*X < v*(w*u)^k := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (8*X) (by decide : 1 < w*u)
    exact ⟨k,hk.trans_le (Nat.le_mul_of_pos_left _ (Nat.mul_pos hd (by unfold e;positivity)))⟩
  have hg := Nat.find_spec he₀
  cases h : Nat.find he₀ with
  | zero => rw [h,pow_zero,mul_one] at hg;omega
  | succ j =>
    have hl := le_of_not_gt (Nat.find_min he₀ (show j < Nat.find he₀ by omega))
    rw [h,mul_pow] at hg
    have hy : d*(e*w^(j+1))=v*w^(j+1) := (mul_assoc ..).symm
    refine ⟨⟨e*w^(j+1),j+1,?_,hd,hb,?_,?_,Nat.mul_le_mul_right _ he,?_⟩⟩
    · refine ⟨i+18*(j+1),?_⟩
      unfold e
      push_cast
      rw [pow_add (2:ℤ) i,pow_mul (2:ℤ) 18]
      rfl
    · rw [hy]
      exact fit hl hf hv
    · rw [hy,mul_assoc]
      exact hg.le
    · unfold Fast
      rw [hy]
      apply (scale hl).trans
      calc
        _ ≤ (2^41)^deg*(2*(d*B))^(deg-num)*X^num := by gcongr
        _ ≤ (2^41)^deg*(2^deg*(d*B)^(deg-num))*X^num := by
          rw [mul_pow 2 (d*B)]
          gcongr;decide
        _ = _ := by
          rw [←mul_assoc,←mul_pow (2^41) 2,show (2:ℕ)^41*2=2^42 by decide]

theorem deal (hd : 0 < d) (hb : 0 < B) (hf : Fits X d B) : Nonempty (Deal X d B) := by
  apply plan hd hb hb
  rw [mul_assoc _ B, ←pow_succ']
  exact hf

end Erdos195.Squall

import Erdos195.SquallPressure

/-! # A simultaneous continuum of power-saving packing scales -/

namespace Erdos195.Squall
open Erdos195.Span Finset

/-- At zoom P the step costs P^(1−2α), not P, relative to the
starting bound. Here α=num/deg and 1−2α=18/2097152. -/
def Short (X P B t : ℕ) :=
  t^deg ≤ (2^45)^deg * B^(deg-num) * X^num * P^18

def Window (X P B : ℕ) := 2^98*B*P^2 ≤ X

variable {X P L B R j k n r t : ℕ}

theorem Fast.short (ht : Fast L 1 (8*(B*P)) t) (h : X=L*P) :
    Short X P B t := by
  have he : deg-num = num+18 := by decide
  unfold Fast at ht
  rw [one_mul, mul_pow 8, mul_pow B] at ht
  unfold Short
  apply ht.trans
  rw [h, mul_pow L]
  have hi : 8^(deg-num) ≤ (8:ℕ)^deg := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have hf : (P:ℕ)^(deg-num) = P^num*P^18 := by rw [he,pow_add]
  rw [hf]
  calc
    _ ≤ (2^42)^deg * (8^deg * (B^(deg-num)*(P^num*P^18))) * L^num := by gcongr
    _ = _ := by
      rw [show (2:ℕ)^45=2^42*8 by decide, mul_pow (2^42) 8]
      have eq (a b c d e f : ℕ) :
          a * (b * (c*(d*e))) * f = a*b*c*(f*d)*e := by ring
      rw [eq]

theorem zoom (hb : 0 < B) (hf : Window (2^k) (2^j) B) :
    ∃ L R n r s : ℕ, Suite (2^k) (2^j) L R n r s 1 ∧ r ≤ k ∧
      8*(B*2^j)*w^s ≤ R ∧ Fast L 1 (8*(B*2^j)) (1048576*R) := by
  have hj : j ≤ k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    refine le_trans ?_ hf
    exact (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  let L := 2^(k-j)
  have hx : 2^k = L*2^j := by unfold L;rw [←pow_add,Nat.sub_add_cancel hj]
  have hf' : 2^92*1*(8*(B*2^j))*2^2 ≤ L := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos j)
    rw [←hx]
    apply le_trans _ hf
    rw [show (2:ℕ)^92*1*(8*(B*2^j))*2^2*2^j=2^97*B*(2^j)^2 by ring]
    gcongr;decide
  obtain ⟨q⟩ := plan (by decide) (by positivity) (by decide) hf'
  obtain ⟨r,hr⟩ := q.width
  have hm : q.m=2^r := by exact_mod_cast hr
  have hu : 2097152*q.m ≤ L := by have := q.room;omega
  have hr' : r ≤ k-j := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (by rw [←hm];change q.m ≤ L;omega)
  let n := 2^(k-j-r)
  have hL : L=n*q.m := by unfold L n;rw [hm,←pow_add,Nat.sub_add_cancel hr']
  have hn : n ≤ u^q.k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q.m by rw [hm];positivity)
    rw [mul_comm _ n,←hL]
    have := q.gap
    rw [one_mul] at this
    omega
  have step := q.step
  rw [one_mul] at step
  exact ⟨L,q.m,n,r,q.k,⟨hx,by positivity,by unfold L;positivity,by decide,by rwa [one_mul],hL,hu,hn⟩,
    by omega,q.price,step⟩

end Erdos195.Squall

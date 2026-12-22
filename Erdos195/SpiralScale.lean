import Erdos195.SpiralLane

/-!
# A single multiplier and the lane just below a multiple of the gcd
-/

namespace Erdos195.Spiral
open Finset ZMod Ripple
noncomputable section

/-- No prime of the modulus appears for the first time at an iterate
of exponent strictly between one and the horizon. -/
def Quiet (M D : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ M → ∀ i : ℕ, 0 < i → i < horizon → q ∣ D^i-1 → q ∣ D-1

variable {N M P D L : ℕ}

theorem make_lane (pos : 0 < M) (odd : Odd M)
    (hd : 1 < D) (quiet : Quiet M D) :
    ∃ B m c : ℕ, 0 < B ∧ 0 < m ∧ B ∣ D-1 ∧ M = B*m ∧
      D*(B-1) = B-1+B*c ∧ Prepared m D c := by
  let B := M.gcd (D-1)
  let m := M / B
  let a := (D-1) / B
  have b : 0 < B := Nat.gcd_pos_of_pos_left _ pos
  have bm : M = B*m := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have ba : D-1 = B*a := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have t : 0 < m := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at bm; omega)
  have f : D*(B-1) = B-1+B*(a*(B-1)) := by
    have hb : D = 1+B*a := by omega
    rw [hb,add_mul,one_mul,mul_assoc]
  refine ⟨B,m,a*(B-1),b,t,Nat.gcd_dvd_right _ _,bm,f,?_⟩
  intro q hq qm i hi lu qi
  have hM := dvd_trans qm (show m ∣ M by rw [bm]; exact Nat.dvd_mul_left _ _)
  have d := quiet q hq hM i hi lu qi
  refine ⟨hq.odd_of_ne_two (by
    rintro rfl
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt dvd_rfl hM)
      (Nat.coprime_two_left.mpr odd)),d,?_⟩
  intro h
  rcases hq.dvd_mul.mp h with e|e
  · exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt qm e)
      (Nat.coprime_div_gcd_div_gcd b)
  · have u : q ∣ B := Nat.dvd_gcd hM d
    have v := Nat.dvd_sub u e
    rw [Nat.sub_sub_self b] at v
    exact hq.not_dvd_one v

variable [NeZero N] {p : ZMod N → ℕ}

omit [NeZero N] in
theorem doubling (odd : Odd N) :
    Function.Bijective ((2:ZMod N) * ·) := by
  obtain ⟨k,e⟩ := odd
  exact double_perm e

theorem positive_debt (hp : Function.Injective p) (odd : Odd N) (nn : 1 < N) :
    0 < (debt p (2 * ·)).card := by
  by_contra! h
  have inc : ∀ x : ZMod N, p x ≤ p (2*x) := by
    intro x
    by_contra! he
    exact h.not_gt (card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  have d : (1:ZMod N) ≠ 2*1 := by
    rw [mul_one,show (2:ZMod N) = 1+1 by norm_num]
    intro e
    have z := add_left_cancel (show (1:ZMod N)+0 = 1+1 by simpa using e)
    have l := (ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using z.symm)
    exact nn.not_ge (Nat.le_of_dvd Nat.one_pos l)
  have lt : ∑ x, p x < ∑ x, p (2*x) := sum_lt_sum
    (fun x _ => inc x) ⟨1,mem_univ _,lt_of_le_of_ne (inc _) (hp.ne d)⟩
  exact lt.ne (Fintype.sum_bijective _ (doubling odd) _ p (fun _ => rfl)).symm

end
end Erdos195.Spiral

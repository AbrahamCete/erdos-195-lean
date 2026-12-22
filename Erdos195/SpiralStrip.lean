import Erdos195.SpiralScale

/-!
# From a quiet factor to a bill for the full diameter
-/

namespace Erdos195.Spiral
open Finset ZMod Ripple
noncomputable section

def tariff (L : ℕ) := 2^L * (8192 + price (2^L) * L)

variable {N M P D L : ℕ} [NeZero N] {p : ZMod N → ℕ}

theorem stretch (odd : Odd N) (L : ℕ) :
    (debt p ((↑(2^L:ℕ) : ZMod N) * ·)).card ≤ L * (debt p (2 * ·)).card := by
  have E : ((↑(2^L:ℕ) : ZMod N) * ·) = ((2:ZMod N)* ·)^[L] := by
    funext x
    rw [plain,Nat.cast_pow,Nat.cast_ofNat]
  rw [E]
  exact power_charge p (doubling odd) L

theorem strip (hp : Function.Injective p) (safe : Safe p)
    (odd : Odd N) (nn : 1 < N) (hl : 0 < L)
    (e : N = P*M) (quiet : Quiet M (2^L)) :
    N ≤ P * (tariff L * (debt p (2* ·)).card) := by
  let D := 2^L
  let E := (debt p (2* ·)).card
  have hd : 1 < D := Nat.one_lt_pow hl.ne' (by decide)
  have he : 0 < E := positive_debt hp odd nn
  have hP : 0 < P := Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at e; omega)
  have hM : 0 < M := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at e; omega)
  have om : Odd M := odd.of_dvd_nat (by rw [e]; exact Nat.dvd_mul_left _ _)
  obtain ⟨B,m,c,b,w,db,bm,spin,prep⟩ := make_lane hM om hd quiet
  let _ : NeZero m := ⟨w.ne'⟩
  have a : m ≤ (8192 + price D * L) * E := by
    rw [add_mul,mul_assoc]
    by_cases large : 8192 ≤ m
    · let Q := P*B
      let R := P*(B-1)
      have v : N = Q*m := by rw [e,bm,← mul_assoc]
      have r : R < Q := Nat.mul_lt_mul_of_pos_left (by omega) hP
      have f : D*R = R+Q*c := by
        unfold R Q
        rw [mul_left_comm D,spin,mul_add,mul_assoc]
      have co : D.Coprime m := (Nat.coprime_two_left.mpr
        (om.of_dvd_nat (show m ∣ M by rw [bm]; exact Nat.dvd_mul_left _ _))).pow_left _
      have mu : Function.Injective ((D:ZMod m) * ·) :=
        ((isUnit_iff_coprime _ _).mpr co).mul_right_injective
      have g : Function.Bijective (wheel (N := m) D c) :=
        Function.Injective.bijective_of_finite (fun _ _ l => mu (add_right_cancel l))
      apply le_add_left
      apply (ample (hp.comp (lane_inj v r)) large (lane_safe v r safe) hd co prep mu g).trans
      exact Nat.mul_le_mul_left _ ((lane_charge v r f).trans (stretch odd L))
    · have h := Nat.mul_le_mul_left 8192 he
      exact le_add_right (le_trans (by omega : m ≤ 8192) (by simpa using h))
  have bD := (Nat.le_of_dvd (by omega : 0 < D-1) db).trans (Nat.sub_le _ _)
  have u : M ≤ tariff L * E := by
    rw [bm,tariff,mul_assoc]
    exact Nat.mul_le_mul bD a
  exact e.le.trans (Nat.mul_le_mul_left _ u)

end
end Erdos195.Spiral

import Erdos195.RippleSign
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Five independent short variables with a zero diagonal

The i-th site of the sampled progression does not see variable i.
Conditional on the other variables, two short variables give a
rectangle in any remaining site. This avoids any wrap or loss from
cutting off a cyclic progression at the endpoints of an interval.
-/

namespace Erdos195.Ripple
open Finset Function
open scoped BigOperators
noncomputable section

abbrev Draw (K : ℕ) := Fin 5 → Fin K

variable {N K : ℕ}

def start (q : Draw K) : ℕ := 1 + ∑ j : Fin 5, j.val * (K - (q j).val)
def step (q : Draw K) : ℕ := 1 + ∑ j : Fin 5, (q j).val
def site (i : ℕ) (q : Draw K) : ℕ := start q + i * step q

theorem step_pos (q : Draw K) : 0 < step q := by unfold step; omega

theorem site_pos (i : ℕ) (q : Draw K) : 0 < site i q := by unfold site start; omega

theorem site_lt (room : 32*K ≤ N) (i : ℕ) (hi : i ≤ 4) (q : Draw K) : site i q < N := by
  have P : 0 < K := (q 0).pos
  have a : start q ≤ 1 + 10*K := by
    have H : ∑ j : Fin 5, j.val*(K-(q j).val) ≤ ∑ j : Fin 5, j.val*K :=
      sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    rw [← sum_mul,show (∑ j : Fin 5, j.val) = 10 by decide] at H
    unfold start
    omega
  have b : step q ≤ 1 + 5*(K-1) := by
    have H : ∑ j : Fin 5, (q j).val ≤ ∑ _j : Fin 5, (K-1) :=
      sum_le_sum fun j _ => by have := (q j).isLt; omega
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at H
    unfold step
    omega
  have h := Nat.mul_le_mul hi b
  unfold site
  omega

variable [NeZero K]

private def swapDraw (j : Fin 5) : Draw K × Fin K ≃ Draw K × Fin K where
  toFun p := (update p.1 j p.2,p.1 j)
  invFun p := (update p.1 j p.2,p.1 j)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

theorem resample (j : Fin 5) (F : Draw K → ℝ) :
    (𝔼 q, F q) = 𝔼 q, 𝔼 v, F (update q j v) := by
  have h := Fintype.expect_equiv (swapDraw (K := K) j)
    (fun p => F (update p.1 j p.2)) (fun p => F p.1) (fun _ => rfl)
  rw [← univ_product_univ,expect_product,expect_product] at h
  simpa only [Fintype.expect_const] using h.symm

theorem resample₂ (j k : Fin 5) (F : Draw K → ℝ) :
    (𝔼 q, F q) = 𝔼 q, 𝔼 v, 𝔼 w, F (update (update q j v) k w) := by
  rw [resample k F,resample j (fun q => 𝔼 w, F (update q k w))]

variable [NeZero N]

def z (N : ℕ) (i : ℕ) (q : Draw K) : ZMod N := (site i q : ZMod N)
def shift (N : ℕ) (i : ℕ) (j : Fin 5) (v : Fin K) : ZMod N :=
  ((i : ZMod N) - j.val) * v.val

omit [NeZero K] [NeZero N] in
theorem z_sum (i : ℕ) (q : Draw K) :
    z N i q = 1 + (i : ZMod N) +
      ∑ j : Fin 5, ((j.val : ZMod N)*K + shift N i j (q j)) := by
  unfold z site start step shift
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_sum,
    Nat.cast_sub (Nat.le_of_lt (q _).isLt),sub_mul,mul_sub,sum_add_distrib,
    sum_sub_distrib,← mul_sum]
  ring

omit [NeZero K] [NeZero N] in
theorem z_update (i : ℕ) (q : Draw K) (j : Fin 5) (v : Fin K) :
    z N i (update q j v) = z N i q - shift N i j (q j) + shift N i j v := by
  rw [z_sum,z_sum]
  let F (a : Fin 5) (b : Fin K) : ZMod N := (a.val : ZMod N)*K + shift N i a b
  have e : ∑ a ∈ univ.erase j, F a (update q j v a) =
      ∑ a ∈ univ.erase j, F a (q a) :=
    sum_congr rfl fun _ h => by rw [update_of_ne (mem_erase.mp h).1]
  rw [← add_sum_erase _ (fun a => F a (update q j v a)) (mem_univ j),
    ← add_sum_erase _ (fun a => F a (q a)) (mem_univ j),e,update_self]
  unfold F
  ring

omit [NeZero K] [NeZero N] in
theorem diagonal (q : Draw K) (j : Fin 5) (v : Fin K) :
    z N j.val (update q j v) = z N j.val q := by
  simp [z_update,shift]

end
end Erdos195.Ripple

import Erdos195.ShoalBill
import Erdos195.BranchInvoice

/-! # Choosing the last affordable row width -/

namespace Erdos195.Shoal
open Branch

variable {J Q R : ℕ} {u F Γ : ℕ → ℕ} {C : ℕ}

def fund (J C A F₀ : ℕ) : Budget where
  scale := 10^26+(C:ℤ)*F₀
  rate := fun k => (2*J+1)*(k+A)
  mono := fun _ _ h => Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)
  cheap := cheap_mul (cheap_linear A) _

def outlay (Q C : ℕ) (F : ℕ → ℕ) (k n : ℕ) : ℤ :=
  2^k * C * F n * (Q:ℤ)^n

theorem Road.fund (w : Road J Q R u F Γ) (A C k : ℕ) :
    outlay Q C F k (k+A) ≤ fee (Shoal.fund J C A (F 0)) k := by
  have hh (n : ℕ) : (F n:ℤ) ≤ F 0*(Q:ℤ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : (F (n+1):ℤ) ≤ (Q:ℤ)*F n := by exact_mod_cast w.ratio n
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (Q:ℤ))]
  have he : (Q:ℤ)=2^J := by exact_mod_cast w.width
  calc
    _ ≤ 2^k*C*((F 0:ℤ)*Q^(k+A))*Q^(k+A) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hh _) (by positivity)) (by positivity)
    _ = (C:ℤ)*F 0*2^(k+J*(k+A)+J*(k+A)) := by
      rw [he,pow_add,pow_add,pow_mul];ring
    _ ≤ (C:ℤ)*F 0*2^((2*J+1)*(k+A)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by nlinarith)
    _ ≤ _ := by
      unfold fee Shoal.fund
      exact mul_le_mul (le_add_of_nonneg_left (by positivity))
        (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity)

theorem Road.spend (w : Road J Q R u F Γ) (hc : 1 ≤ C) (A k : ℕ) (X : ℤ)
    (hx : fee (Shoal.fund J C A (F 0)) k ≤ X) :
    ∃ n : ℕ, k+A ≤ n ∧ outlay Q C F k n ≤ X ∧
      6*X ≤ 2^k*↑(6*C*Q*Q*F n*Q^n) := by
  have hp := w.big
  have hb (n : ℕ) : (Q:ℤ)^n ≤ outlay Q C F k n := by
    have := w.pos n
    exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by decide)) (by omega)) (by omega))
  have hs : ∃ n, X < outlay Q C F k n := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt X (show 1 < (Q:ℤ) by omega)
    exact ⟨n,hn.trans_le (hb n)⟩
  let m := Nat.find hs
  have hv : X < outlay Q C F k m := Nat.find_spec hs
  have ht : k+A < m := by
    by_contra! h
    apply hv.not_ge
    refine le_trans ?_ ((w.fund A C k).trans hx)
    unfold outlay
    have := w.bigger h
    gcongr;omega
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  refine ⟨n,by omega,not_lt.mp (Nat.find_min hs (show n < m by omega)),?_⟩
  rw [he,outlay,pow_succ] at hv
  have hh : (F (n+1):ℤ) ≤ Q*(F n:ℤ) := by exact_mod_cast w.ratio n
  push_cast
  linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2^k*C*(Q:ℤ)^n*Q)]

end Erdos195.Shoal

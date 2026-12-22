import Erdos195.RipplePatch

/-!
# From a rank partition to tests on three sites

Replace one coordinate at a time by an independent draw from the
empirical distribution. Two finite sums suffice for the replacement,
since the factor in the third coordinate can absorb the whole test.
-/

namespace Erdos195.Ripple
open Finset
open scoped BigOperators
noncomputable section

variable {N K : ℕ} [NeZero N] {α : Type*} [LinearOrder α]

def pin (a b : α) : ℝ := if b = a then 1 else 0
def bal (L : ZMod N → α) (a : α) (x : ZMod N) : ℝ :=
  pin a (L x) - 𝔼 y, pin a (L y)
def threshold : ℝ := 1/10^20
def Flat (L : ZMod N → α) : Prop :=
  ∀ a r, ‖fourier (bal L a) r‖ ≤ threshold

theorem pin_bound (a b : α) : |pin a b| ≤ 20 := by
  unfold pin
  split <;> norm_num

variable [Fintype α]

theorem decompose (L : ZMod N → α) (x y z : ZMod N) (F : α → α → α → ℝ) :
    F (L x) (L y) (L z) - (𝔼 t, F (L t) (L y) (L z)) =
      ∑ a, ∑ b, bal L a x * pin b (L y) * F a b (L z) := by
  simp only [bal,sub_mul,sum_sub_distrib,expect_mul,← expect_sum_comm]
  simp [pin,ite_mul]

omit [LinearOrder α] in
private theorem bounded_sum (few : Fintype.card α ≤ 8192) (F : α → α → ℝ)
    (b : ∀ a c, |F a c| ≤ threshold * 25600) :
    |∑ a, ∑ c, F a c| ≤ 1/100000 := by
  have C : (Fintype.card α : ℝ) ≤ 8192 := by exact_mod_cast few
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _a : α, ∑ _c : α, threshold * 25600 := by
      exact sum_le_sum fun a _ => (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun c _ => b a c)
    _ ≤ _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul,threshold]
      nlinarith only [mul_self_le_mul_self (Nat.cast_nonneg _) C]

variable [NeZero K] {L : ZMod N → α}

theorem Flat.replace (h : Flat L) (few : Fintype.card α ≤ 8192)
    (room : 32*K ≤ N) (wide : N ≤ 64*K)
    (i j k : ℕ) (u : Three i j k) (F : α → α → α → ℝ)
    (b : ∀ a b c, |F a b c| ≤ 20) :
    |(𝔼 q : Draw K, F (L (z N i q)) (L (z N j q)) (L (z N k q))) -
      (𝔼 q : Draw K, 𝔼 t, F (L t) (L (z N j q)) (L (z N k q)))| ≤ 1/100000 := by
  rw [← expect_sub_distrib]
  simp only [decompose L _ _ _ F,expect_sum_comm]
  refine bounded_sum few _ fun a c => ?_
  exact triangle room wide i j k u (bal L a) (fun x => pin c (L x))
    (fun x => F a c (L x)) (by unfold threshold; norm_num) (h a)
    (fun _ => pin_bound _ _) (fun _ => b _ _ _)

private theorem test_bound (f : ZMod N → ℝ) (b : ∀ x, |f x| ≤ 20) :
    |𝔼 x, f x| ≤ 20 :=
  (abs_expect_le _ _).trans (expect_le univ_nonempty fun x _ => b x)

theorem Flat.mixed (h : Flat L) (few : Fintype.card α ≤ 8192)
    (room : 32*K ≤ N) (wide : N ≤ 64*K) :
    Mixed L (fun i (q : Draw K) => L (z N i q)) := by
  intro i j k t F b
  have a := h.replace few room wide k i j (by unfold Three at *; omega)
    (fun c a b => F a b c) (fun _ _ _ => b _ _ _)
  have c := h.replace few room wide j i k (by unfold Three at *; omega)
    (fun b a _ => 𝔼 z, F a b (L z))
    (fun _ _ _ => test_bound _ (fun _ => b _ _ _))
  have d := h.replace few room wide i j k t
    (fun a _ _ => 𝔼 y, 𝔼 z, F a (L y) (L z))
    (fun _ _ _ => test_bound _ (fun _ => test_bound _ (fun _ => b _ _ _)))
  simp only [Fintype.expect_const,abs_le] at a c d
  unfold iid
  rw [abs_le]
  constructor <;> linarith only [a,c,d]

end
end Erdos195.Ripple

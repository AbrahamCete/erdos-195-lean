import Erdos195.SailScout
import Erdos195.SailAlarm

/-!
# Exponential packets at any summable logarithmic tariff

At every call, select the cheaper child by conditional measure. It is
enough to control its step-two count; the other child's step-two
count can be arbitrary. The unspent exponent doubles as we descend.
-/

namespace Erdos195.Sail
open Chord Tide Surf Finset

noncomputable def bill (a : ℕ → ℕ) (n : ℕ) :=
  ∑ j ∈ range n, (a (j+2) : ℝ) / 2^j

theorem bill_next (a : ℕ → ℕ) (n : ℕ) :
    bill a (n+1) = a 2 + bill (fun i => a (i+1)) n / 2 := by
  unfold bill
  rw [sum_range_succ',add_comm,div_eq_mul_inv (∑ j ∈ range n, _) (2:ℝ),sum_mul]
  simp only [zero_add,pow_zero,div_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ,←div_eq_mul_inv,div_div,show i+1+2=i+2+1 by omega]

theorem bill_nonneg (a : ℕ → ℕ) (n : ℕ) : 0 ≤ bill a n :=
  sum_nonneg fun _ _ => by positivity

variable {w : Board} {Z : Stop} {a : ℕ → ℕ} {G u : ℤ} {n P : ℕ}

private theorem resize {b v B U : ℤ} (h : Cross w b v G)
    (e : B*(B*U) = b*(b*v)) : Cross w B U G := by
  unfold Tide.Cross
  rw [e]
  exact h

/-- Only the visited branch is needed for the local comparison. -/
theorem reach (hp : Function.Injective w.p) (e : Alarm w Z a (n+2)) (hZ : 2*Z.size < 1)
    (hg : 1 ≤ G) (hu : 1 ≤ u) (hz : u*G ≤ 2*u^(2^n:ℕ))
    (hf : 8 + bill a n ≤ (P : ℝ)) : Cross w (2^P) u G := by
  induction n generalizing w Z a G u P with
  | zero =>
    intro x y ho hw _ _ f hx
    have hm : G ≤ 2^P*(2^P*u)*G := by
      have h : (1:ℤ) ≤ 2^P := one_le_pow₀ (by decide)
      have ha : 1 ≤ 2^P*u := by nlinarith
      have := mul_le_mul_of_nonneg_right
        (show 1 ≤ 2^P*(2^P*u) by nlinarith) (by omega : 0 ≤ G)
      simpa using this
    have := abs_le.mp hw
    norm_num at hz
    have hG : G ≤ 2 := by nlinarith
    apply f.unit hp (by decide : (0:ℤ)<1) Beacon.one (by decide) x y (y-x)
      ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by ring) ho _ hx
    rw [abs_le]
    omega
  | succ n ih =>
    obtain ⟨r,hr,hZ'⟩ := select hZ
    have e' : Alarm (w.down r) (Z.part 1 r) (fun i => a (i+1)) (n+2) :=
      e.down r
    rw [bill_next] at hf
    let m := a 2 + 8
    have ht : m ≤ P := by
      have hh : (a 2 : ℝ) + 8 ≤ P := by linarith [bill_nonneg (fun i => a (i+1)) n]
      exact_mod_cast hh
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
    let b : ℤ := 2^m
    let v : ℤ := 2^k*(2^k*u)
    have h₀ : (1:ℤ) ≤ 2^k := one_le_pow₀ (by decide)
    have hv : u ≤ v := by
      have h₁ : u ≤ 2^k*u := by nlinarith
      unfold v
      nlinarith
    have hs : 96*((((w.down r).starts 2).card:ℤ)+1) ≤ b := by
      have he : (((w.down r).starts 2).card:ℤ)+1 ≤ 2*2^(a 2) := by
        exact_mod_cast e'.two hZ'
      unfold b m
      rw [pow_add]
      linarith [show (0:ℤ) < 2^(a 2) by positivity]
    have hb : 64 ≤ b := by
      have h : (1:ℤ) ≤ 2^(a 2) := one_le_pow₀ (by decide)
      unfold b m
      rw [pow_add]
      linarith
    apply resize (b := b) (v := v) _ (by unfold b v; rw [pow_add]; ring)
    apply step hp (e.guard hZ) hg hb hs (by omega) _ hr
    intro z h₁ h₂
    have h₃ : u*z ≤ G := by
      have he : u ≤ b*v := by nlinarith
      exact (mul_le_mul_of_nonneg_right he (by omega : 0 ≤ z)).trans h₂
    have h₄ := mul_le_mul_of_nonneg_left h₃ (by omega : 0 ≤ u)
    rw [pow_succ' 2 n,pow_mul,pow_two] at hz
    apply resize (b := 2^(1+m+k+k)) (v := u*u) _
      (by unfold b v; simp only [pow_add,pow_one]; ring)
    refine ih (child_inj hp r) e' hZ' h₁ (by nlinarith) (by linarith) ?_
    unfold m at hf ⊢
    push_cast at hf ⊢
    linarith [Nat.cast_nonneg (α := ℝ) (a 2)]

end Erdos195.Sail

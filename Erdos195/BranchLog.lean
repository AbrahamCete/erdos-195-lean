import Erdos195.BranchRay

/-! # A concrete logarithmic price and an arbitrary leading saving -/

namespace Erdos195.Branch
open Surge

/-- With binary logarithms rounded down. -/
def logs (X : ℕ) := Nat.log 2 X * (Nat.log 2 (Nat.log 2 X)+1)^2

def bill (D j : ℕ) := 2^(j/2) + D + tariff D j

theorem cheap_bill (D : ℕ) : Cheap (bill D) := by
  have hb : Cheap (fun j => 2^(j/2)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num))
    intro j
    rw [Nat.cast_pow,Nat.cast_ofNat,div_le_iff₀ (by positivity),←mul_pow]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by norm_num : (2:ℝ) ≤ (3/4*2)^2) (j/2)
    rw [←pow_mul] at h
    exact h.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hd : Cheap (fun _ => D) := by
    apply (summable_geometric_two.mul_left (D:ℝ)).congr
    intro j
    rw [div_pow,one_pow,mul_one_div]
  exact cheap_add (cheap_add hb hd) (cheap_tariff D)

theorem purchase {j D X : ℕ} (h : 2^(bill D j) ≤ X) :
    D*2^j ≤ 4*logs X := by
  let L := Nat.log 2 X
  let g := Nat.log 2 L
  have hp : bill D j ≤ L := Nat.le_log_of_pow_le (by decide) h
  unfold bill tariff at hp
  have he : j/2 ≤ g := Nat.le_log_of_pow_le (by decide) (by omega)
  have : 1 ≤ (2:ℕ)^(j/2) := one_le_pow₀ (by decide)
  have hc : D*(2^j/(j+1)^2+1) ≤ L := by rw [mul_add,mul_one];omega
  have hh : j+1 ≤ 2*(g+1) := by omega
  calc
    _ ≤ D*((j+1)^2*(2^j/(j+1)^2+1)) :=
      Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ _ (by positivity)).le
    _ = D*(2^j/(j+1)^2+1)*(j+1)^2 := by ring
    _ ≤ L*(2*(g+1))^2 := Nat.mul_le_mul hc (Nat.pow_le_pow_left hh _)
    _ = 4*logs X := by change _ = 4*(L*(g+1)^2);ring

variable {p : Ranking} {s r d K : ℤ}

theorem Fires.light (h : Fires p s r d K) (hk : 0 < K) (m J B n : ℕ) :
    ∃ x t : ℤ, d ∣ x-r ∧ d*2^J ∣ t ∧ 0 < s*t ∧ (B:ℤ) < s*x ∧
      (m:ℤ)*(t*t) ≤ (s*x)*(logs (s*x).toNat : ℤ) ∧ n ≤ p (x+2*t) ∧ Tide.Desc p x t := by
  let D := 4*m*K.toNat
  obtain ⟨j,x,t,w⟩ := h _ (cheap_bill D) J (B+1) n
  have hx : (B:ℤ) < s*x := by
    have := (le_mul_of_one_le_right (by positivity) (Grid.step (k := j))).trans w.large
    omega
  have hb : (2:ℤ)^(bill D j) ≤ (s*x).toNat :=
    w.price.trans (Int.self_le_toNat _)
  have he := purchase (D := D) (j := j) (X := (s*x).toNat) (by exact_mod_cast hb)
  have h₁ : (4:ℤ)*m*K*2^j ≤ 4*(logs (s*x).toNat : ℤ) := by
    rw [←Int.toNat_of_nonneg hk.le]
    exact_mod_cast he
  refine ⟨x,t,w.base,(mul_dvd_mul_left _ (pow_dvd_pow _ w.mesh)).trans w.stride,
    w.forward,hx,?_,w.late,w.back⟩
  linarith [mul_le_mul_of_nonneg_right h₁ (by omega : 0 ≤ s*x),
    mul_le_mul_of_nonneg_left w.cost (by positivity : 0 ≤ (m:ℤ))]

end Erdos195.Branch

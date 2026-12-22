import Erdos195.RillRates

/-! # Paying for a near-square-root step and a constant odd alphabet together -/

namespace Erdos195.Rill

def Narrow (K : ℕ) (X t : ℤ) := t^(2*K) ≤ X^(K+1)

variable {K : ℕ} {u v X Y : ℤ}

theorem Narrow.weaken (h : Narrow K X u) (hv : 0 ≤ v) (hle : v ≤ u)
    (hx : 0 ≤ X) (hxy : X ≤ Y) : Narrow K Y v :=
  (pow_le_pow_left₀ hv hle _).trans (h.trans (pow_le_pow_left₀ hx hxy _))

theorem Narrow.bound (h : Narrow K X u) (hk : 0 < K) (hx : 1 ≤ X) : u ≤ X :=
  le_of_pow_le_pow_left₀ (by omega : 2*K ≠ 0) (by omega : 0 ≤ X)
    (h.trans (pow_le_pow_right₀ hx (by omega)))

theorem Narrow.half (h : Narrow K X (2*u)) (hk : 0 < K) (hx : 0 ≤ X) (hy : X ≤ 2*Y) :
    Narrow K Y u := by
  apply Int.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℤ)^(2*K))
  have hh := h.trans (pow_le_pow_left₀ hx hy _)
  rw [mul_pow,mul_pow] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by omega))
      (pow_nonneg (by omega : 0 ≤ Y) _))

private theorem total (hx : 0 < X) (hc : u^(4*K) ≤ X) (hw : v^(4*K) ≤ X^(2*K+1)) :
    Narrow K X (u*v) := by
  unfold Narrow
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (by positivity)
  rw [←pow_mul,←pow_mul,show 2*K*2=4*K by omega,show (K+1)*2=(2*K+1)+1 by omega,
    pow_succ',mul_pow]
  exact mul_le_mul hc hw
    (by rw [show 4*K=2*(2*K) by omega,pow_mul];positivity) hx.le

def Setup.factor (s : Setup K) := 2*(100+price s.Z*(s.Q:ℤ)^4)

theorem Setup.cost (s : Setup K) : 1 ≤ price s.Z := by
  have hh := s.big
  unfold price
  nlinarith

theorem Setup.pos (s : Setup K) : 1 ≤ s.factor := by
  have hh := s.cost
  unfold factor
  linarith [mul_nonneg (by omega : 0 ≤ price s.Z) (by positivity : 0 ≤ (s.Q:ℤ)^4)]

theorem Setup.range (s : Setup K) (hx : 1 ≤ X) :
    ∃ k : ℕ, 6*X ≤ (s.S:ℤ)^(k+4) ∧ ((s.Q:ℤ)^k)^(4*K) ≤ X^(2*K+1) := by
  have hs : 1 < s.S := by have := s.grow;omega
  let k := Nat.log s.S X.toNat
  have hl : s.S^k ≤ X.toNat := Nat.pow_log_le_self _ (by omega)
  have hu : X.toNat < s.S^(k+1) := Nat.lt_pow_succ_log_self hs _
  have hv : 6*X.toNat ≤ s.S^(k+4) := calc
    _ ≤ s.S*s.S^(k+1) := Nat.mul_le_mul s.grow hu.le
    _ = s.S^(k+2) := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hw : (s.Q^k)^(4*K) ≤ X.toNat^(2*K+1) := calc
    _ = (s.Q^(4*K))^k := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ (s.S^(2*K+1))^k := Nat.pow_le_pow_left s.rate _
    _ = (s.S^k)^(2*K+1) := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left hl _
  rw [show X = (X.toNat:ℤ) by omega]
  exact ⟨k,by exact_mod_cast hv,by exact_mod_cast hw⟩

theorem Setup.bill (s : Setup K) (hx : 1 ≤ X) (ha : 1 ≤ u) (hq : 1 ≤ v)
    (hc : (s.factor*u*v)^(4*K) ≤ X) :
    ∃ n : ℕ, 4 ≤ n ∧ 6*X ≤ (s.S:ℤ)^n ∧
      Narrow K X (2*(u*(v*(100+price s.Z*(s.Q:ℤ)^n)))) := by
  obtain ⟨k,hd,hw⟩ := s.range hx
  have hh : 1 ≤ (s.Q:ℤ)^k := one_le_pow₀ (by have := s.pl.big;omega)
  have hp := s.cost
  refine ⟨k+4,by omega,hd,(total hx hc hw).weaken (by positivity) ?_ (by omega) le_rfl⟩
  unfold factor
  rw [pow_add]
  linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ u*v)]

end Erdos195.Rill

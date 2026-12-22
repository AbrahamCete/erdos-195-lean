import Erdos195.ShoalPower

/-! # Exact width and density exponents for the power schedule -/

namespace Erdos195.Shoal

def mark (c d m : ℕ) := m*(c-d)-1

def Wide (c d m : ℕ) (P : Pattern) :=
  ¬Summable fun j : ℕ =>
    ((sites P j).card:ℝ)/((2:ℝ)^j)^((mark c d m:ℝ)/(m*c:ℕ))

variable {c d m J Q R A : ℕ} {P P' : Pattern}

theorem Power.target (s : Power c d m J Q R A) : m*d+1+mark c d m=m*c := by
  have hh := Nat.mul_le_mul_left m (show d+1 ≤ c from s.less)
  have := s.tune
  unfold mark;rw [Nat.mul_sub];rw [Nat.mul_succ] at hh
  omega

theorem Power.balance (s : Power c d m J Q R A) (j : ℕ) :
    (tariff R A J j)^(m*c) * (2^j)^(mark c d m) ≤ (2^j)^(m*c) := by
  have he : (tariff R A J j)^(m*c) = (2^(J*(j/J)))^(m*d+1) := by
    unfold tariff
    rw [pow_mul (2:ℕ),←s.bits,←s.step,←pow_mul,←pow_mul,←pow_mul,s.rate]
    ring_nf
  rw [he]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.mul_div_le j J)) _)) ?_
  rw [←pow_add,s.target]

theorem Power.clearance (s : Power c d m J Q R A) (j : ℕ) :
    ((2:ℤ)^j)^d ≤ (2^(J*d)*(aperture J (boost R A) j:ℤ))^c := by
  let i := j/(J+1)
  have hr := s.digits
  have hd := s.less
  have hc := s.pos
  have he : ((2:ℤ)^(J+1))^d ≤ ((R:ℤ)^A)^c := by
    have hh : (2:ℤ)^J=(R:ℤ)^(2*m*c) := by exact_mod_cast s.bits.symm.trans s.step.symm
    rw [pow_succ,hh,mul_pow,←pow_mul,←pow_mul,s.rate,add_mul,one_mul,pow_add]
    rw [show 2*m*c*d=2*m*d*c by ring]
    have hv : (2:ℤ) ≤ R := by omega
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (pow_le_pow_left₀ (by decide) hv _).trans
      (pow_le_pow_right₀ (by omega) hd.le)
  have hw : j ≤ J+(J+1)*i := by
    have := Nat.div_add_mod j (J+1)
    have := Nat.mod_lt j (by omega : 0 < J+1)
    unfold i;omega
  have hp : (1:ℤ) ≤ 2^(J*d) := one_le_pow₀ (by decide)
  calc
    _ ≤ ((2:ℤ)^(J+(J+1)*i))^d := by gcongr;norm_num
    _ = 2^(J*d)*(((2:ℤ)^(J+1))^d)^i := by
      rw [pow_add,mul_pow,pow_mul (2:ℤ) J d,←pow_mul _ d i,
        ←pow_mul,←pow_mul,show (J+1)*i*d=(J+1)*d*i by ring,←pow_mul,←mul_assoc]
    _ ≤ ((2:ℤ)^(J*d))^c * (((R:ℤ)^A)^c)^i :=
      mul_le_mul (by simpa using pow_le_pow_right₀ hp (show 1 ≤ c from hc))
        (pow_le_pow_left₀ (by positivity) he _) (by positivity) (by positivity)
    _ = _ := by
      unfold aperture boost i
      rw [mul_pow,Nat.cast_pow]
      simp only [←pow_mul]
      ring_nf

theorem Power.wide (s : Power c d m J Q R A) (t : Thick (tariff R A J) P) :
    Wide c d m P := by
  intro he
  apply t
  apply he.of_nonneg_of_le (fun _ => by positivity)
  intro j
  have hm := s.tune
  have hc := s.pos
  let e := (mark c d m:ℝ)/(m*c:ℕ)
  have hh : (tariff R A J j:ℝ)*((2:ℝ)^j)^e ≤ 2^j := by
    apply le_of_pow_le_pow_left₀ (by positivity : m*c ≠ 0) (by positivity)
    rw [mul_pow,←Real.rpow_mul_natCast (by positivity)]
    unfold e
    rw [div_mul_cancel₀ _ (by positivity),Real.rpow_natCast]
    exact_mod_cast s.balance j
  rw [Nat.cast_mul,div_le_div_iff₀ (by positivity) (by positivity),mul_right_comm,
    mul_comm ((sites P j).card:ℝ)]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

theorem Wide.mono (t : Wide c d m P) (h : ∀ i, (sites P i).card ≤ (sites P' i).card) :
    Wide c d m P' := by
  intro he
  apply t
  apply he.of_nonneg_of_le (fun _ => by positivity)
  intro i
  have := h i
  gcongr

end Erdos195.Shoal

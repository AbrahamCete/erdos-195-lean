import Erdos195.ShoalShoals

/-! # The general power trade-off

Choose α = d/c < 1 and an integer m ≥ 2. At height growing faster
than step^(1+α), the residue-count exponent approaches 1−α:
the loss in it is 1/(mc).
-/

namespace Erdos195.Shoal

def boost (R A n : ℕ) := R^(A*n)
def tariff (R A J j : ℕ) := R^((A+1)*(j/J))

structure Power (c d m J Q R A : ℕ) : Prop where
  pos : 0 < c
  tune : 2 ≤ m
  less : d < c
  digits : 1 < R
  step : R^(2*m*c) = Q
  bits : Q = 2^J
  words : (J+1)^2 ≤ R
  rate : A = 2*m*d+1

variable {c d m J Q R A : ℕ}

theorem power_setup (hd : d < c) (hm : 2 ≤ m) :
    ∃ J Q R A, Power c d m J Q R A := by
  let s := Rill.setup (m*c-1)
  have he : 2*m*c = 2*(m*c-1)+2 := by
    have := Nat.mul_pos (by omega : 0 < m) (by omega : 0 < c)
    rw [mul_assoc];omega
  refine ⟨s.J,s.Q,s.R,2*m*d+1,by omega,hm,hd,by have := s.pl.room;omega,
    ?_,s.pl.width,s.pl.words,rfl⟩
  rw [he];exact (stretch _).symm

theorem Power.large (s : Power c d m J Q R A) : 1 < Q := by
  have hc := s.pos
  have hm := s.tune
  rw [←s.step];exact Nat.one_lt_pow (by positivity) s.digits

theorem Power.room (s : Power c d m J Q R A) : A+1+1 ≤ 2*m*c := by
  have := Nat.mul_le_mul_left (2*m) (show d+1 ≤ c from s.less)
  rw [Nat.mul_succ] at this
  have := s.tune
  rw [s.rate];omega

theorem Power.front (s : Power c d m J Q R A) : 2*R^(A+1) ≤ Q := by
  have := s.digits
  calc
    _ ≤ R*R^(A+1) := Nat.mul_le_mul_right _ s.digits
    _ = R^(A+1+1) := (pow_succ' _ _).symm
    _ ≤ _ := (Nat.pow_le_pow_right (by omega) s.room).trans_eq s.step

theorem Power.size (s : Power c d m J Q R A) : 0 < J := by
  have := s.large
  have he := s.bits
  by_contra! h
  rw [show J=0 by omega,pow_zero] at he
  omega

theorem Power.slow (s : Power c d m J Q R A) : Slow (tariff R A J) J := by
  have := s.digits
  refine ⟨fun _ _ h => Nat.pow_le_pow_right (by omega)
    (Nat.mul_le_mul_left _ (Nat.div_le_div_right h)),?_⟩
  intro i
  unfold tariff
  rw [Nat.add_div_right _ s.size,Nat.mul_succ,pow_add,mul_comm (R^_),←mul_assoc,←s.bits]
  exact Nat.mul_le_mul_right _ s.front

theorem Power.road (s : Power c d m J Q R A) :
    Road J Q R id (boost R A) (tariff R A J) := by
  have hr := s.digits
  have hq := s.large
  refine ⟨hq,s.bits,s.words,hr,fun _ => le_rfl,fun _ => one_le_pow₀ (by omega),
    fun _ _ h => Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ h),
    ?_,s.slow.mono,?_,?_⟩
  · intro i
    unfold boost
    rw [Nat.mul_succ,pow_add,mul_comm (R^_)]
    exact Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_right (by omega) (by have := s.room;omega : A ≤ 2*m*c)).trans_eq s.step)
  · intro i
    unfold boost tariff
    rw [Nat.mul_div_cancel_left _ s.size,add_mul,one_mul,pow_add]
    exact le_rfl
  have hv : ((R:ℝ)^(A+1))/Q < 1 := by
    rw [div_lt_one (by positivity)]
    have := s.front
    have : 0 < R^(A+1) := by positivity
    exact_mod_cast (by omega : R^(A+1) < Q)
  apply (summable_geometric_of_lt_one (by positivity) hv).congr
  intro i
  unfold toll boost
  simp only [id_eq,Nat.cast_pow,div_pow,pow_add,pow_one,mul_pow,pow_mul]

end Erdos195.Shoal

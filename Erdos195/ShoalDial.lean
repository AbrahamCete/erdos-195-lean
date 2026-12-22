import Erdos195.ShoalCylinder

/-! # A subpower of the logarithm in the divergence test -/

namespace Erdos195.Shoal

def level (R K i : ℕ) := Nat.clog (R^K) (i+1)
def dial (R J K i : ℕ) := R^(level R K (i/J))

variable {J Q R K : ℕ}

theorem stretch (K : ℕ) : (Rill.setup K).Q = (Rill.setup K).R^(2*K+2) := by
  change 2^(16*(2*K+2)*(2*K+2)) = (2^(16*(2*K+2))) ^(2*K+2)
  rw [pow_mul]

private theorem level_succ (hr : 2 ≤ R) (hk : 0 < K) (i : ℕ) :
    level R K (i+1) ≤ level R K i+1 := by
  have hh : 1 < R^K := Nat.one_lt_pow hk.ne' hr
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  exact (by omega : i+1+1 ≤ (i+1)*2).trans
    (Nat.mul_le_mul (Nat.le_pow_clog hh _) hh)

theorem dial_bound (hr : 2 ≤ R) (hk : 0 < K) (i : ℕ) :
    (dial R J K i)^K ≤ R^K*(i+1) := by
  unfold dial
  rw [←pow_mul,Nat.mul_comm, pow_mul]
  have hb : 1 < R^K := Nat.one_lt_pow hk.ne' hr
  by_cases hv : i/J=0
  · rw [hv,level,Nat.zero_add,Nat.clog_one_right,pow_zero]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have he : 1 < i/J+1 := Nat.succ_lt_succ (Nat.pos_of_ne_zero hv)
  have ht := Nat.clog_pos hb he
  have hh := Nat.pow_pred_clog_lt_self hb he
  unfold level
  rw [←Nat.succ_pred_eq_of_pos ht,pow_succ']
  apply Nat.mul_le_mul_left
  exact hh.le.trans (Nat.add_le_add_right (Nat.div_le_self _ _) _)

theorem slow_dial (hr : 2 ≤ R) (hk : 0 < K) (hj : 0 < J) (hv : 2*R ≤ 2^J) :
    Slow (dial R J K) J := by
  have hp : 0 < R := by omega
  refine ⟨fun i j he => Nat.pow_le_pow_right hp
    (Nat.clog_mono_right _ (Nat.add_le_add_right (Nat.div_le_div_right he) _)),?_⟩
  intro i
  unfold dial;rw [Nat.add_div_right _ hj]
  calc
    _ ≤ 2*R^(level R K (i/J)+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp
      (level_succ hr hk _))
    _ ≤ _ := by rw [pow_succ',←mul_assoc];exact Nat.mul_le_mul_right _ hv

private theorem log_total (hr : 2 ≤ R) (hk : 0 < K) (hq : R^(2*K+1) ≤ Q) :
    Summable (toll Q R (level R K) (fun _ => 1)) := by
  have hp : 0 < Q := lt_of_lt_of_le (by positivity) hq
  apply ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ)))).of_nonneg_of_le
    (fun _ => by unfold toll;positivity)
  intro i
  unfold toll
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,Nat.cast_one,one_mul]
  have hh : i+1 ≤ (R^K)^(level R K i) := Nat.le_pow_clog (Nat.one_lt_pow hk.ne' hr) _
  exact_mod_cast (calc
    R^(level R K i)*(i+1)^2 ≤ R^(level R K i)*((R^K)^(level R K i))^2 := by gcongr
    _ = (R^(2*K+1))^(level R K i) := by rw [←pow_mul,←pow_mul,←pow_add,←pow_mul];ring_nf
    _ ≤ Q^(level R K i) := Nat.pow_le_pow_left hq _)

theorem log_schedule (hk : 0 < K) :
    ∃ J Q R, 2 ≤ R ∧ Slow (dial R J K) J ∧
      Road J Q R (level R K) (fun _ => 1) (dial R J K) := by
  let s := Rill.setup K
  have hq := s.pl.big
  have hr := s.pl.room
  have hw := s.pl.width
  have hj : 0 < s.J := by
    by_contra! h
    rw [show s.J=0 by omega,pow_zero] at hw
    omega
  have hv : 2*s.R ≤ 2^s.J := by rw [←hw];nlinarith [s.pl.extra]
  have he : s.R^(2*K+1) ≤ s.Q :=
    (Nat.pow_le_pow_right (by omega : 0 < s.R) (by omega : 2*K+1 ≤ 2*K+2)).trans_eq
      (stretch K).symm
  refine ⟨s.J,s.Q,s.R,by omega,slow_dial (by omega) hk hj hv,⟨hq,hw,s.pl.words,
    by omega,?_,fun _ => le_rfl,monotone_const,fun _ => by omega,?_,?_,
    log_total (by omega) hk he⟩⟩
  · intro i
    exact Nat.clog_le_of_le_pow ((show i+1 ≤ 2^i from Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_left (Nat.one_lt_pow hk.ne' (by omega)) _))
  · exact (slow_dial (by omega) hk hj hv).mono
  intro i
  rw [one_mul,dial,Nat.mul_div_cancel_left _ hj]

end Erdos195.Shoal

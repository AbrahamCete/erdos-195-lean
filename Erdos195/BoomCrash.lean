import Erdos195.BoomReturn

/-! # A finite obstruction to the coexistence of the two uniform signs -/

namespace Erdos195.Boom
open Erdos195.Keel Erdos195.Mast

variable {M H L E t n m : ℕ} {r : ℕ → ℕ → Prop}

/-- Look at the first increase on a doubling ladder. -/
theorem Drive.launch (f : Drive L E M H r) (wide : M < 2^n) (cap : L*2^n ≤ H) :
    ∃ z : ℕ, 0 < z ∧ L ∣ z ∧ z ≤ L*2^n ∧ Rises r z := by
  have p := f.start
  have h := f.far le_rfl (by rw [mul_comm M];gcongr) cap
  by_contra! no
  have back (j) (hj : j ≤ n) : r (L*2^(j+1)) (L*2^j) := by
    rw [pow_succ,←mul_assoc]
    have w : 0 < L*2^j := by positivity
    apply (f.chart.total (show L*2^j ≠ L*2^j*2 by omega)).resolve_left
    rw [mul_comm _ 2]
    exact no _ w (dvd_mul_right ..) (by gcongr)
  have path (j) (hj : j ≤ n) : r L (L*2^j) := by
    induction hj using Nat.decreasingInduction with
    | self => exact h
    | of_succ j e ih => exact f.chart.trans ih (back j e.le)
  have u := path 0 (Nat.zero_le _)
  rw [pow_zero,mul_one] at u
  exact f.chart.asymm u u

theorem Drive.crash (f : Drive L E M H r) (ht : 0 < t)
    (div : L ∣ t) (b : Rises r t) (cap : 3*(t*(3*E)^m) ≤ H)
    (wide : M*(2*E)^m < (3*E)^m) : False := by
  have e := (f.ladder ht div b cap).2
  have p := f.rate
  have y := Nat.mul_lt_mul_of_pos_left wide ht
  have u : L ≤ 2*(t*(2*E)^m) :=
    (Nat.le_of_dvd ht div).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans
      (Nat.le_mul_of_pos_left _ (by decide)))
  have z : M*(2*(t*(2*E)^m)) ≤ 3*(t*(3*E)^m) := by
    linarith only [y,Nat.zero_le (t*(3*E)^m)]
  exact f.chart.asymm e (f.far u z cap)

theorem halt (L E M : ℕ) (lp : 0 < L) (ep : 0 < E) :
    ∃ H : ℕ, 0 < H ∧ ∀ {r : ℕ → ℕ → Prop}, Drive L E M H r → False := by
  obtain ⟨n,_,h⟩ := stretch (show 1<2 by decide) (by decide) M
  rw [one_pow,mul_one] at h
  obtain ⟨m,_,w⟩ := stretch (show 2*E<3*E by omega) (by positivity) M
  refine ⟨3*(L*2^n*(3*E)^m),by positivity,?_⟩
  intro r f
  have := Nat.le_mul_of_pos_right (L*2^n) (show 0<(3*E)^m by positivity)
  obtain ⟨z,hz,div,le,q⟩ := f.launch h (by omega)
  exact f.crash hz div q (by gcongr) w

theorem impossible (M : ℕ) (hp : 0 < M) :
    ∃ H : ℕ, 0 < H ∧ ∀ {r : ℕ → ℕ → Prop}, Fence M H r → False := by
  let N := 16*M
  obtain ⟨H,_,h⟩ := halt (3*N) (3^(N-1)) (2*M) (by unfold N;omega) (by positivity)
  exact ⟨1+H,by omega,fun f => h (f.drive le_rfl)⟩

end Erdos195.Boom

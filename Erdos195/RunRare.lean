import Erdos195.RunVariable

/-! # A logarithmic lower bound outside a power-small set of times -/

open Finset

namespace Erdos195.Runs

variable {m j N : ℕ}

theorem trade {R C : ℕ} (h : R*m ≤ j)
    (base : (16:ℕ)^3*20^C*5^R ≤ 6^R) :
    (16^m)^3*toll j (C*m+1) ≤ 20*3^j := by
  have room : (16^m)^3*20^(C*m)*5^j ≤ 6^j := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    have hh := Nat.mul_le_mul (Nat.pow_le_pow_left base m)
      (Nat.pow_le_pow_left (show 5 ≤ 6 by decide) r)
    rw [pow_add,pow_add,← mul_assoc,← pow_mul, mul_comm m 3,pow_mul 16,
      pow_mul 20,pow_mul 5,pow_mul 6]
    simpa only [mul_pow,mul_assoc] using hh
  have ht := toll_simple j (C*m+1)
  rw [pow_succ] at ht
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^j by positivity)
  calc
    _ = (16^m)^3*(2^j*toll j (C*m+1)) := by ring
    _ ≤ (16^m)^3*(20^(C*m)*20*5^j) := by
      exact Nat.mul_le_mul_left _ ht
    _ = 20*((16^m)^3*20^(C*m)*5^j) := by ring
    _ ≤ 20*6^j := Nat.mul_le_mul_left _ room
    _ = _ := by rw [show 6 = 2*3 by decide,mul_pow]; ring

theorem top {R : ℕ} (hn : 3^R ≤ N) :
    ∃ j : ℕ, R ≤ j ∧ N ≤ 3^j ∧ 3^j ≤ 3*N := by
  have hx : ∃ j : ℕ, R ≤ j ∧ N ≤ 3^j := by
    refine ⟨R+N,by omega,?_⟩
    exact (Nat.lt_pow_self (n := N) (a := 3) (by decide)).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  let j := Nat.find hx
  obtain ⟨h1,h2⟩ := Nat.find_spec hx
  refine ⟨j,h1,h2,?_⟩
  change R ≤ j at h1
  rcases h1.eq_or_lt with he | he
  · rw [← he]; omega
  · have h' := Nat.find_min hx (m := j-1) (show j-1 < j by omega)
    have h3 : 3^(j-1) < N := by
      by_contra!
      exact h' ⟨by omega,by omega⟩
    calc
      _ = 3^(j-1)*3 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ ≤ _ := by omega

/-- Among at most N selected integers ordered without a four, at most
`207 m² N / 16^m` final points of nonempty prefixes permit a cover by
at most `3m` runs. The common step is allowed to vary with the prefix. -/
theorem rare {p : Ranking} {S M : Finset ℤ}
    (hp : Function.Injective p) (h4 : FourFree p) (sub : M ⊆ S)
    (hm : ∀ w ∈ M, Simple p S (3*m) w) (cap : #S ≤ N)
    (hn : 3^(150*m) ≤ N) :
    16^m*#M ≤ 207*m^2*N := by
  obtain ⟨j,hj,h0,h1⟩ := top hn
  have h := variable_bound hp h4 sub hm cap h0 (by positivity : 0 < 16^m)
  have hl : 16^m ≤ N := by
    apply le_trans _ hn
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide +kernel) m
  have early : 16^m*(2*N/16^m+1) ≤ 3*N := by
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mul_div_le (2*N) (16^m)
    omega
  have late := (trade hj (C := 6) (by decide +kernel)).trans (Nat.mul_le_mul_left 20 h1)
  rw [show 6*m = 2*(3*m) by omega] at late
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ h
    _ = (3*m)*(3*m)*(16^m*(2*N/16^m+1))+
          3*m*((16^m)^3*toll j (2*(3*m)+1)) := by ring
    _ ≤ (3*m)*(3*m)*(3*N)+3*m*(20*(3*N)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ early) (Nat.mul_le_mul_left _ late)
    _ ≤ _ := by
      have hh := Nat.mul_le_mul_right N (Nat.le_self_pow (n := 2) (by decide) m)
      nlinarith

end Erdos195.Runs

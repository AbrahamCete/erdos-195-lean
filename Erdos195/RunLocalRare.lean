import Erdos195.RunLocal

/-! # A power-small run exception uniform in the time origin -/

open Finset

namespace Erdos195.Runs

variable {m N A : ℕ}

private theorem room (hm : 6 ≤ m) : 4*(3*m)*(3*m) ≤ 16^m := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    rw [pow_succ 16]
    nlinarith

theorem rare_window {p : Ranking} {S M : Finset ℤ}
    (hp : Function.Injective p) (h4 : FourFree p) (sub : M ⊆ S)
    (hs : ∀ w ∈ M, Simple p S (3*m) w) (ht : During p A N M)
    (hm : 6 ≤ m) (hn : 3^(256*m) ≤ N) :
    16^m*#M ≤ 500*m^2*N := by
  obtain ⟨j,hj,h0,h1⟩ := top hn
  have h := local_bound hp h4 sub hs ht h0 (by positivity) (room hm)
  have hl : (16^m)^3 ≤ N := by
    apply le_trans _ hn
    rw [← pow_mul,mul_comm m 3,pow_mul 16,pow_mul 3]
    exact Nat.pow_le_pow_left (by decide +kernel) m
  have he : 4*N + 2*16^m ≤ 6*N := by
    have := (Nat.le_self_pow (n := 3) (by decide) (16^m)).trans hl
    omega
  have late := (trade hj (C := 12) (by decide +kernel)).trans (Nat.mul_le_mul_left 20 h1)
  rw [show 12*m = 2*(2*(3*m)) by omega] at late
  calc
    _ ≤ _ := h
    _ = (3*m)*(3*m)*(4*N+2*16^m) +
          (2*(3*m)*((16^m)^3*toll j (2*(2*(3*m))+1)) + (16^m)^3) := by ring
    _ ≤ (3*m)*(3*m)*(6*N) + (2*(3*m)*(20*(3*N)) + N) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ he)
        (Nat.add_le_add (Nat.mul_le_mul_left _ late) hl)
    _ ≤ _ := by
      have hh := Nat.mul_le_mul_right N (Nat.le_self_pow (n := 2) (by decide) m)
      have hh' := Nat.mul_le_mul_right N (show 1 ≤ m by omega)
      nlinarith only [hh,hh']

end Erdos195.Runs

import Erdos195.AtollErrors

/-! # One error estimate for every interval inside a selected prefix -/

namespace Erdos195.Atoll
open Reef

namespace Script
variable {N : ℕ} (s : Script) {j : ℕ} {y : ℤ}

private theorem one (hN : 6 ≤ N) (i : ℕ) (y : ℤ) :
    s.errors (N*(i+1)) y + N*(s.blocks hN).misses i y ≤
    s.errors (N*i) y + 6 + N*(s.blocks hN).misses (i+1) y := by
  by_cases h : (s.blocks hN).good i y
  · have hh := s.exactOn (show N*i+6 ≤ N*(i+1) by rw [Nat.mul_succ];omega) h
    have := (s.stretch y (show N*i ≤ N*i+6 by omega)).2
    rw [hh,((s.blocks hN).count i y).2 h]
    omega
  have he : (s.blocks hN).misses (i+1) y = (s.blocks hN).misses i y + 1 := by
    classical
    simp [Rule.misses,Finset.range_add_one,Finset.filter_insert,h]
  rw [he,Nat.mul_succ,Nat.mul_succ]
  have := (s.stretch y (show N*i ≤ N*i+N by omega)).2
  omega

private theorem many (hN : 6 ≤ N) (y : ℤ) {i j : ℕ} (h : i ≤ j) :
    s.errors (N*j) y + 6*i + N*(s.blocks hN).misses i y ≤
    s.errors (N*i) y + 6*j + N*(s.blocks hN).misses j y := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := s.one hN j y
    omega

/-- Slope 1/M with a common additive allowance of 416N, even on
short intervals crossing the boundaries of blocks. -/
theorem density {hN : 6 ≤ N} (hc : (s.blocks hN).guide.cost j y ≤ credit N)
    {i l M : ℕ} (hi : i ≤ l) (hl : l ≤ j) (hm : 6*M ≤ N) :
    M*s.errors l y+i ≤ M*(s.errors i y+416*N)+l := by
  by_cases hz : M=0
  · simp [hz,hi]
  have hn : 0 < N := by omega
  have hd : i/N ≤ l/N := Nat.div_le_div_right hi
  have hg := s.many hN y hd
  have hu := Nat.mul_le_mul_left N
    (((s.blocks hN).mono y (Nat.div_le_div_right hl)).trans (s.limit hc))
  have hr := Nat.lt_mul_div_succ l hn
  have hr' := Nat.lt_mul_div_succ i hn
  rw [Nat.mul_succ] at hr hr'
  have := s.stretch y (Nat.mul_div_le i N)
  have := s.stretch y (Nat.mul_div_le l N)
  have he : s.errors l y + 6*(i/N) ≤ s.errors i y + 415*N + 6*(l/N) := by omega
  have h₁ := Nat.mul_le_mul_left M he
  have h₂ := Nat.mul_le_mul_right (l/N-i/N) hm
  rw [Nat.mul_sub,Nat.mul_sub] at h₂
  have h₃ := Nat.mul_le_mul_left (6*M) hd
  have h₄ := Nat.mul_le_mul_left N hd
  have h₅ := Nat.le_mul_of_pos_left N (show 0<M by omega)
  simp only [mul_add,mul_left_comm M 6,mul_left_comm M 415,mul_left_comm M 416,
    mul_assoc] at h₁ h₂ h₃ ⊢
  omega

end Script

end Erdos195.Atoll

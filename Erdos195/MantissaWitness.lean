import Erdos195.MantissaBands

/-! # Seven templates for all the other step sizes -/

namespace Erdos195.Mantissa

private theorem scale_witness (n : ℕ) (h : ℤ)
    (hl : 16*↑((4:ℕ)^n) < h) (hu : h < 64*↑((4:ℕ)^n))
    (h₁ : h ≠ 24*↑((4:ℕ)^n)) (h₂ : h ≠ 32*↑((4:ℕ)^n)) (h₃ : h ≠ 48*↑((4:ℕ)^n)) :
    ∃ x, Twin x h := by
  let R : ℤ := ↑((4:ℕ)^n)
  have hp : (0:ℕ) < 4^n := by positivity
  have hh : (16*R < h ∧ h ≤ 20*R) ∨ (20*R < h ∧ h < 24*R) ∨
      (24*R < h ∧ h ≤ 30*R) ∨ (30*R < h ∧ h < 32*R) ∨
      (32*R < h ∧ h ≤ 44*R) ∨ (44*R < h ∧ h < 48*R) ∨
      (48*R < h ∧ h < 64*R) := by unfold R; omega
  rcases hh with hh | hh | hh | hh | hh | hh | hh
  · refine ⟨176*R-h-1, ?_, ?_, ?_⟩
    · apply band n 155 160 175 176 103 (by decide +kernel) <;>
        unfold mag <;> split <;> omega
    · apply band n 175 176 192 196 110 (by decide +kernel) <;>
        unfold mag <;> split <;> omega
    · apply band n 192 196 208 216 113 (by decide +kernel) <;>
        unfold mag <;> split <;> omega
  · refine ⟨34*R-h, ?_, ?_, ?_⟩
    · apply band n 0 14 34 35 65 (by decide +kernel) <;>
        unfold mag <;> split <;> omega
    · apply band n 34 35 54 58 73 (by decide +kernel) <;>
        unfold mag <;> split <;> omega
    · apply band n 54 58 74 82 115 (by decide +kernel) <;>
        unfold mag <;> split <;> omega
  · refine ⟨28*R-h-1, ?_, ?_, ?_⟩
    · apply band n 0 4 27 28 70 (by decide +kernel) <;>
        unfold mag <;> split <;> omega
    · apply band n 27 28 52 58 73 (by decide +kernel) <;>
        unfold mag <;> split <;> omega
    · apply band n 52 58 76 88 114 (by decide +kernel) <;>
        unfold mag <;> split <;> omega
  · refine ⟨68*R-2*h, ?_, ?_, ?_⟩
    · apply band n 0 8 36 38 77 (by decide +kernel) <;>
        unfold mag <;> split <;> omega
    · apply band n 36 38 68 69 120 (by decide +kernel) <;>
        unfold mag <;> split <;> omega
    · apply band n 68 69 98 100 123 (by decide +kernel) <;>
        unfold mag <;> split <;> omega
  · refine ⟨80*R-2*h-1, ?_, ?_, ?_⟩
    · apply band n 0 16 35 48 65 (by decide +kernel) <;>
        unfold mag <;> split <;> omega
    · apply band n 35 48 79 80 115 (by decide +kernel) <;>
        unfold mag <;> split <;> omega
    · apply band n 79 80 112 124 119 (by decide +kernel) <;>
        unfold mag <;> split <;> omega
  · refine ⟨184*R-h, ?_, ?_, ?_⟩
    · apply band n 136 140 184 185 100 (by decide +kernel) <;>
        unfold mag <;> split <;> omega
    · apply band n 184 185 228 232 107 (by decide +kernel) <;>
        unfold mag <;> split <;> omega
    · apply band n 228 232 272 280 152 (by decide +kernel) <;>
        unfold mag <;> split <;> omega
  · refine ⟨112*R-2*h-1, ?_, ?_, ?_⟩
    · apply band n 0 16 48 64 64 (by decide +kernel) <;>
        unfold mag <;> split <;> omega
    · apply band n 48 64 111 112 102 (by decide +kernel) <;>
        unfold mag <;> split <;> omega
    · apply band n 111 112 160 176 103 (by decide +kernel) <;>
        unfold mag <;> split <;> omega

private theorem tiny {h : ℤ}
    (hh : h = 5 ∨ h = 7 ∨ h = 9 ∨ h = 10 ∨ h = 11 ∨ h = 13 ∨ h = 14 ∨ h = 15) :
    ∃ x, Twin x h := by
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨3, ?_, ?_, ?_⟩ <;> constructor <;> apply raw_lt <;> decide +kernel
  · refine ⟨3, ?_, ?_, ?_⟩ <;> constructor <;> apply raw_lt <;> decide +kernel
  · refine ⟨1, ?_, ?_, ?_⟩ <;> constructor <;> apply raw_lt <;> decide +kernel
  · refine ⟨-1, ?_, ?_, ?_⟩ <;> constructor <;> apply raw_lt <;> decide +kernel
  · refine ⟨-3, ?_, ?_, ?_⟩ <;> constructor <;> apply raw_lt <;> decide +kernel
  · refine ⟨1, ?_, ?_, ?_⟩ <;> constructor <;> apply raw_lt <;> decide +kernel
  · refine ⟨-1, ?_, ?_, ?_⟩ <;> constructor <;> apply raw_lt <;> decide +kernel
  · refine ⟨-3, ?_, ?_, ?_⟩ <;> constructor <;> apply raw_lt <;> decide +kernel

/-- The excluded magnitudes are exactly the first two odd parts. -/
def Allowed (h : ℤ) : Prop :=
  ∀ k : ℕ, h ≠ 2^k ∧ h ≠ 3*2^k

theorem twin {h : ℤ} (hp : 0 < h) (ha : Allowed h) : ∃ x, Twin x h := by
  by_cases hh : h < 16
  · have := ha 0
    have := ha 1
    have := ha 2
    have := ha 3
    apply tiny
    omega
  let n := Nat.log 4 (h.toNat / 16)
  have hl : 4^n ≤ h.toNat / 16 := Nat.pow_log_le_self _ (by omega)
  have hu : h.toNat / 16 < 4^(n+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at hu
  have ht (i : ℕ) : (2:ℤ)^(2*n+i) = ↑((4:ℕ)^n)*2^i := by
    rw [pow_add, pow_mul]; push_cast; rfl
  have h₀ := ha (2*n+4)
  have h₁ := ha (2*n+3)
  have h₂ := ha (2*n+5)
  rw [ht] at h₀ h₁ h₂
  exact scale_witness n h (by omega) (by omega) (by omega) (by omega) (by omega)

end Erdos195.Mantissa

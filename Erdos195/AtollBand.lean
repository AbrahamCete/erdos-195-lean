import Erdos195.AtollDensity

/-! # Local error bounds survive arbitrary prefix extensions -/

namespace Erdos195.Atoll
open Reef

/-- Error growth on every subinterval has slope at most 1/M with
the specified additive slack, simultaneously for M ≤ K. -/
def Band (s : Script) (x : ℤ) (a b K slack : ℕ) :=
  ∀ (i l M : ℕ), a ≤ i → i ≤ l → l ≤ b → M ≤ K →
    M*s.errors l x + i ≤ M*(s.errors i x+slack) + l

namespace Band
variable {s : Script} {x y : ℤ} {a b c K D E : ℕ}

theorem perfect (h : ∀ i, a ≤ i → i < b → s.ok i x) : Band s x a b K 0 := by
  intro i l M hi hh hl _
  rw [s.exactOn hh (fun j hj hu => h _ (by omega) (by omega)),Nat.add_zero]
  omega

theorem move (h : Band s x a b K D) (he : (2:ℤ)^b ∣ y-x) : Band s y a b K D := by
  intro i l M hi hh hl hm
  rw [s.agree he hl,s.agree he (hh.trans hl)]
  exact h i l M hi hh hl hm

theorem join (h : Band s x a b K D) (g : Band s x b c K E) :
    Band s x a c K (D+E) := by
  intro i l M hi hh hl hm
  by_cases hu : l ≤ b
  · exact (h i l M hi hh hu hm).trans (by gcongr;omega)
  by_cases hv : b ≤ i
  · exact (g i l M hv hh hl hm).trans (by gcongr;omega)
  have he := h i b M hi (by omega) le_rfl hm
  have hf := g b l M le_rfl (by omega) hl hm
  simp only [mul_add] at he hf ⊢
  omega

theorem pull {k : ℕ} {r d : ℤ} {hd : Odd d}
    (h : Band (s.pull k r d hd) y 0 b K D) :
    Band s (r+d*2^k*y) k (k+b) K D := by
  intro i l M hi hh hl hm
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ l by omega)
  rw [s.pull_errors hd,s.pull_errors hd]
  have he := h i l M (by omega) (by omega) (by omega) hm
  simp only [mul_add] at he ⊢
  omega

end Band

end Erdos195.Atoll

import Erdos195.Dilation

/-!
# Only one rise of length two per arithmetic line

A jump propagates at three times the step to all three residues. Two
jumps would thus give two jumps a smaller number of steps apart.
-/

namespace Erdos195.Directional

variable {R : RelationZ} {a d : ℤ}

def Jump (R : RelationZ) (a d : ℤ) := R a (a+d) ∧ R (a+d) (a+2*d)

theorem either (h : Directional R) (a : ℤ) (hd : 0 < d) :
    R a (a+d) ∨ R (a+d) (a+2*d) := by
  by_contra hn
  obtain ⟨hl,hr⟩ := not_or.mp hn
  exact h.falling a d hd ((h.total (by omega : a+d ≠ a+2*d)).resolve_left hr)
    ((h.total (by omega : a ≠ a+d)).resolve_left hl)

theorem push_three (h : Directional R) (hd : 0 < d) (hj : Jump R a d) :
    Jump R a (3*d) := by
  refine ⟨h.stretch hd hj.1, ?_⟩
  have hh := h.either (a+2*d) hd
  rw [show a+2*d+d = a+3*d by omega] at hh
  have hf := hh.resolve_left (h.rising a d hd hj.1 hj.2)
  rw [show a+2*d+2*d = a+3*d+d by omega] at hf
  simpa only [show a+3*d+3*d = a+2*(3*d) by omega] using h.stretch hd hf

theorem middle_three (h : Directional R) (hd : 0 < d) (hj : Jump R a d) :
    Jump R (a-2*d) (3*d) := by
  have hl := h.stretch_left hd hj.1
  have hr := h.stretch (a := a+d) hd (by rw [show a+d+d = a+2*d by omega]; exact hj.2)
  unfold Jump
  rw [show a-2*d+3*d = a+d by omega, show a-2*d+2*(3*d) = a+d+3*d by omega]
  exact ⟨hl,hr⟩

private theorem separated (h : Directional R) (hd : 0 < d) (hj : Jump R a d)
    (n : ℕ) (hn : 0 < n) (hk : Jump R (a+(n:ℤ)*d) d) : False := by
  induction n using Nat.strong_induction_on generalizing a d with
  | h n ih =>
    by_cases h₁ : n = 1
    · subst n
      simp only [Nat.cast_one,one_mul] at hk
      apply h.rising a d hd hj.1 hj.2
      simpa only [show a+d+d = a+2*d by omega,show a+d+2*d = a+3*d by omega] using hk.2
    have hp : 0 < 3*d := by omega
    by_cases h₀ : n%3 = 0
    · apply ih (n/3) (by omega) hp (h.push_three hd hj) (by omega)
      rw [show a+((n/3:ℕ):ℤ)*(3*d) = a+(n:ℤ)*d by
        have hn' : (n:ℤ) = ((n/3:ℕ):ℤ)*3 := by omega
        rw [hn']; ring]
      exact h.push_three hd hk
    by_cases h₂ : n%3 = 2
    · by_cases he : n = 2
      · subst n
        apply h.rising a d hd hj.1 hj.2
        simpa only [Nat.cast_ofNat,show a+2*d+d = a+3*d by omega] using hk.1
      apply ih (n/3) (by omega) hp (h.push_three hd hj) (by omega)
      rw [show a+((n/3:ℕ):ℤ)*(3*d) = a+(n:ℤ)*d-2*d by
        have hn' : (n:ℤ) = ((n/3:ℕ):ℤ)*3+2 := by omega
        rw [hn']; ring]
      exact h.middle_three hd hk
    · apply ih (n/3+1) (by omega) hp (h.middle_three hd hj) (by omega)
      rw [show a-2*d+((n/3+1:ℕ):ℤ)*(3*d) = a+(n:ℤ)*d by
        have hn' : (n:ℤ) = ((n/3+1:ℕ):ℤ)*3-2 := by omega
        rw [hn']; ring]
      exact h.push_three hd hk

theorem one_jump (h : Directional R) (hd : 0 < d) {b : ℤ}
    (hdv : d ∣ b-a) (ha : Jump R a d) (hb : Jump R b d) : a = b := by
  have aux {x y : ℤ} (hxy : x < y) (hd' : d ∣ y-x) (hx : Jump R x d)
      (hy : Jump R y d) : False := by
    obtain ⟨z,hz⟩ := hd'
    have hz' : 0 < z := pos_of_mul_pos_right (show 0 < d*z by omega) hd.le
    apply h.separated hd hx z.toNat (by omega)
    rw [Int.toNat_of_nonneg hz'.le,mul_comm z d,← hz,add_sub_cancel]
    exact hy
  rcases lt_trichotomy a b with hl|he|hg
  · exact (aux hl hdv ha hb).elim
  · exact he
  · exact (aux hg (by obtain ⟨z,hz⟩ := hdv; exact ⟨-z,by rw [mul_neg]; omega⟩ : d ∣ a-b) hb ha).elim

end Erdos195.Directional

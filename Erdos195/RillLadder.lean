import Erdos195.RillRules

/-! # Nested finite rows and their reflected rows -/

namespace Erdos195.Rill

def Ladder (P : RelationZ → ℤ → Prop) (R : RelationZ) (n : ℕ) :=
  ∀ i j : ℕ, i+j=n → ∀ r : ℤ, 0 ≤ r → r < 2^i → P (Sub R r (2^i)) (2^j)

variable {P : RelationZ → ℤ → Prop} {R : RelationZ} {n i j : ℕ} {r : ℤ}

theorem Ladder.top (h : Ladder P R n) : P R (2^n) := by
  have hz : Sub R 0 1 = R := by funext x y; simp [Sub]
  simpa [hz] using h 0 n (by omega) 0 (by decide) (by simp)

theorem Ladder.sub (h : Ladder P R (i+j)) (hr : 0 ≤ r) (hr' : r < 2^i) :
    Ladder P (Sub R r (2^i)) j := by
  intro u v huv a ha hb
  have hh : (0:ℤ) < 2^i := by positivity
  have hm := mul_le_mul_of_nonneg_left (show a+1 ≤ 2^u by omega) hh.le
  rw [mul_add,mul_one] at hm
  have hs := h (i+u) v (by omega) (r+2^i*a) (by positivity) (by rw [pow_add];omega)
  have he : Sub (Sub R r (2^i)) a (2^u) = Sub R (r+2^i*a) (2^(i+u)) := by
    funext x y; simp only [Sub,pow_add];ring_nf
  rw [he]
  exact hs

theorem Ladder.down (h : Ladder P R (n+1)) (hr : Bit r) : Ladder P (Sub R r 2) n := by
  unfold Bit at hr
  rw [Nat.add_comm] at h
  simpa using h.sub (i := 1) (r := r) (by omega) (by norm_num;omega)

/-- A profile of the far ends, or the time-and-space reversal of
the near ends, has the same one-switch and carry rules. -/
theorem Ladder.rev (h : Ladder Rules R n) : Ladder Rules (Rev R (2^n)) n := by
  intro i j hij r hr hr'
  have hg := (h i j hij (2^i-1-r) (by omega) (by omega)).rev
  have he : Sub (Rev R (2^n)) r (2^i) =
      Rev (Sub R (2^i-1-r) (2^i)) (2^j) := by
    funext x y
    simp only [Sub,Rev,← hij,pow_add]; ring_nf
  rw [he]; exact hg

/-- No incoming rise at any of the first d dyadic strides. -/
def Bare (R : RelationZ) (d : ℕ) (x : ℤ) := ∀ i : ℕ, i < d → ¬ R (x-2^i) x

theorem Bare.first {x : ℤ} (h : Bare R (j+1) x) : Nimble R x := by
  simpa [Nimble] using h 0 (by omega)

theorem Bare.down {x : ℤ} (h : Bare R (j+1) (2*x+r)) : Bare (Sub R r 2) j x := by
  intro i hi
  unfold Sub
  rw [show r+2*(x-2^i)=2*x+r-2^(i+1) by ring,add_comm r (2*x)]
  exact h _ (by omega)

def Exposed (R : RelationZ) (n d : ℕ) (A : ℤ → Prop) :=
  ∀ x, A x → 0 ≤ x ∧ x < 2^n ∧ Bare R d x

theorem Exposed.down {A : ℤ → Prop}
    (h : Exposed R (n+1) (j+1) A) (hr : Bit r) :
    Exposed (Sub R r 2) n j (child A r) := by
  intro x hx
  obtain ⟨hl,hu,hb⟩ := h (2*x+r) hx
  unfold Bit at hr
  rw [pow_succ] at hu
  exact ⟨by omega,by omega,hb.down⟩

end Erdos195.Rill

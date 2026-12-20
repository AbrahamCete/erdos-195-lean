import Erdos195.StretchLayer

/-!
# Ternary cuts with arbitrarily ordered fibres

Each ternary node chooses a single slow child. Only the binary answers
"did I take the slow child?" are sorted lexicographically. All ties can
be broken arbitrarily, even simultaneously on infinitely many fibres.
-/

namespace Erdos195.Stretch.Tree

abbrev Holes := ℕ → ℤ → ℤ

def mark (e : Holes) (x : ℤ) (k : ℕ) : Bool :=
  decide (x / 3^k % 3 = e k (x % 3^k) % 3)

def trace (e : Holes) (x : ℤ) : Lex (ℕ → Bool) := toLex (mark e x)

def before (e : Holes) (R : RelationZ) : RelationZ := fun x y =>
  trace e x < trace e y ∨ (trace e x = trace e y ∧ R x y)

variable {e : Holes} {R : RelationZ} {x y d u : ℤ} {k : ℕ}

theorem line (e : Holes) (h : Line R) : Line (before e R) where
  asymm := by
    rintro x y (h₁ | ⟨he,h₁⟩) (h₂ | ⟨hf,h₂⟩)
    · exact lt_asymm h₁ h₂
    · exact h₁.ne hf.symm
    · exact h₂.ne he.symm
    · exact h.asymm h₁ h₂
  trans := by
    rintro x y z (h₁ | ⟨he,h₁⟩) (h₂ | ⟨hf,h₂⟩)
    · exact Or.inl (h₁.trans h₂)
    · exact Or.inl (hf ▸ h₁)
    · exact Or.inl (he.symm ▸ h₂)
    · exact Or.inr ⟨he.trans hf,h.trans h₁ h₂⟩
  total := by
    intro x y hn
    rcases lt_trichotomy (trace e x) (trace e y) with l|m|r
    · exact Or.inl (Or.inl l)
    · exact (h.total hn).imp (fun h₁ => Or.inr ⟨m,h₁⟩) (fun h₂ => Or.inr ⟨m.symm,h₂⟩)
    · exact Or.inr (Or.inl r)

theorem shift (e : Holes) (k : ℕ) (x u : ℤ) :
    mark e (x+3^k*u) k = decide ((x/3^k+u)%3 = e k (x%3^k)%3) := by
  rw [mark,Int.add_mul_ediv_left _ _ (by positivity),Int.add_mul_emod_self_left]

theorem period (e : Holes) (k : ℕ) (x v : ℤ) :
    mark e (x+3^(k+1)*v) k = mark e x k := by
  rw [pow_succ,mul_assoc,shift,Int.add_mul_emod_self_left,mark]

theorem entry (h : before e R x y) (hd : (3:ℤ)^k ∣ y-x) :
    mark e x k ≤ mark e y k := by
  rcases h with ⟨i,hi,hu⟩ | ⟨he,_⟩
  · rcases lt_trichotomy i k with l|rfl|r
    · obtain ⟨u,hu'⟩ := (pow_dvd_pow (3:ℤ) (show i+1 ≤ k from l)).trans hd
      change mark e x i < mark e y i at hu
      rw [show y = x+3^(i+1)*u by omega,period] at hu
      exact (lt_irrefl _ hu).elim
    · exact hu.le
    · exact le_of_eq (hi k r)
  · exact le_of_eq (congrArg (fun f : Lex (ℕ → Bool) => f k) he)

theorem split (d : ℤ) (hd : d ≠ 0) : ∃ k : ℕ, ∃ u : ℤ, d = 3^k*u ∧ u%3 ≠ 0 := by
  by_cases he : d%3 = 0
  · obtain ⟨k,u,hu,hn⟩ := split (d/3) (by omega)
    exact ⟨k+1,u,by rw [pow_succ',mul_assoc,← hu]; omega,hn⟩
  · exact ⟨0,d,by simp,he⟩
termination_by d.natAbs
decreasing_by omega

theorem unequal (a b u : ℤ) (hu : u%3 ≠ 0)
    (h₁ : decide (a%3 = b%3) = decide ((a+u)%3 = b%3))
    (h₂ : decide ((a+u)%3 = b%3) = decide ((a+2*u)%3 = b%3)) : False := by
  simp only [decide_eq_decide] at h₁ h₂
  have h : (a+u)%3 = (a%3+u%3)%3 := Int.add_emod _ _ _
  have g : (a+2*u)%3 = (a%3+2*(u%3))%3 := by
    rw [Int.add_emod,Int.mul_emod,Int.add_emod (a%3) (2*(u%3)),Int.mul_emod (2:ℤ) (u%3)]
    simp
  rw [h] at h₁ h₂
  rw [g] at h₂
  have ha : a%3 = 0 ∨ a%3 = 1 ∨ a%3 = 2 := by omega
  have hb : b%3 = 0 ∨ b%3 = 1 ∨ b%3 = 2 := by omega
  have hn : u%3 = 1 ∨ u%3 = 2 := by omega
  revert h₁ h₂
  rcases ha with l|l|l <;> rcases hb with r|r|r <;> rcases hn with v|v <;>
    rw [l,r,v] <;> decide

theorem safe (e : Holes) (h : Line R) : Safe 0 (before e R) := by
  intro x y _ ha hb hc
  have hn : y-x ≠ 0 := by
    intro he
    have := show x = y by omega
    exact (line e h).asymm ha (this ▸ ha)
  obtain ⟨k,u,hu,hn⟩ := split _ hn
  have ha' := entry ha (k := k) ⟨u,hu⟩
  have hb' := entry hb (k := k) ⟨u,by omega⟩
  have hc' := entry hc (k := k) ⟨u,by omega⟩
  rw [show 3*y-2*x = x+3^(k+1)*u by rw [pow_succ',mul_assoc]; omega,period] at hc'
  have h₁ := ha'.antisymm (hb'.trans hc')
  have h₂ := hb'.antisymm (hc'.trans ha')
  rw [show 2*y-x = x+3^k*(2*u) by rw [mul_left_comm]; omega,shift] at h₂
  rw [show y = x+3^k*u by omega,shift] at h₁ h₂
  exact unequal _ _ _ hn h₁ h₂

end Erdos195.Stretch.Tree

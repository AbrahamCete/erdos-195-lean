import Erdos195.Alternator
import Mathlib.Tactic.Linarith

/-! # A quadratic clean interval suffices for all periodic-square tests -/

namespace Erdos195.Parallel

def Wide (V : ℤ) := 2*V*V+V

def Sign (R : RelationZ) (h x : ℤ) := R x (x+h)

/-- A jump is an ordered triple, in either of the two directions. -/
def Jump (R : RelationZ) (h x : ℤ) := Sign R h x ↔ Sign R h (x+h)

def Stable (R : RelationZ) (U V B : ℤ) :=
  ∀ h, U ≤ h → h ≤ V → ∀ x, B ≤ x → x ≤ B+Wide V → ¬ Jump R h x

/-- Periodically repeat the first two h-blocks of the clean sample. -/
def wave (R : RelationZ) (B h x : ℤ) := Sign R h (B + (x-B)%(2*h))

structure Chart (U V : ℤ) (T : ℤ → ℤ → Prop) : Prop where
  turn : ∀ h, U ≤ h → h ≤ V → Tog (T h) h
  face : ∀ a b, U ≤ a → a ≤ V → U ≤ b → b ≤ V → Square (T a) (T b) a b

variable {R : RelationZ} {U V B h x a b : ℤ}

private theorem wave_move (R : RelationZ) (B h x z : ℤ) :
    wave R B h (x+2*h*z) ↔ wave R B h x := by
  unfold wave
  rw [show x+2*h*z-B = x-B+2*h*z by ring,Int.add_mul_emod_self_left]

namespace Stable

variable (s : Stable R U V B) (hU : 0 < U)
include s hU

theorem agree (hu : U ≤ h) (hv : h ≤ V) (hx : B ≤ x) (hx' : x ≤ B+Wide V+h) :
    Sign R h x ↔ wave R B h x := by
  suffices hh : ∀ i : ℕ, ∀ z : ℤ, B ≤ z → z ≤ B+Wide V+h →
      (z-B).toNat ≤ i → (Sign R h z ↔ wave R B h z) by
    exact hh _ _ hx hx' le_rfl
  intro i
  induction i with
  | zero =>
    intro z hz _ hi
    have := show z = B by omega
    subst z
    simp [wave]
  | succ i ih =>
    intro z hz hz' hi
    by_cases hsmall : z-B < 2*h
    · unfold wave
      rw [Int.emod_eq_of_lt (by omega) hsmall,show B+(z-B) = z by omega]
    have h₁ := s h hu hv (z-2*h) (by omega) (by omega)
    have h₂ := s h hu hv (z-h) (by omega) (by omega)
    unfold Jump at h₁ h₂
    rw [show z-2*h+h = z-h by omega] at h₁
    rw [show z-h+h = z by omega] at h₂
    have he := wave_move R B h (z-2*h) 1
    rw [show z-2*h+2*h*1 = z by ring] at he
    rw [he, ← ih (z-2*h) (by omega) (by omega) (by omega)]
    tauto

theorem turn (hu : U ≤ h) (hv : h ≤ V) : Tog (wave R B h) h := by
  intro x
  let y := B+(x-B)%(2*h)
  have hy : B ≤ y ∧ y < B+2*h := by
    have := Int.emod_nonneg (x-B) (by omega : 2*h ≠ 0)
    have := Int.emod_lt_of_pos (x-B) (by omega : 0 < 2*h)
    unfold y
    omega
  have hw : 2*h ≤ Wide V := by
    unfold Wide
    nlinarith
  have hn := s h hu hv y hy.1 (by omega)
  unfold Jump at hn
  have he : x = y+2*h*((x-B)/(2*h)) := by
    have := Int.emod_add_mul_ediv (x-B) (2*h)
    unfold y
    omega
  rw [show x+h = y+h+2*h*((x-B)/(2*h)) by
    conv => lhs; lhs; rw [he]
    ring,wave_move,← s.agree hU hu hv (by omega : B ≤ y+h) (by omega)]
  change Sign R h (y+h) ↔ ¬ Sign R h y
  tauto

theorem face (hr : Line R) (ha : U ≤ a) (ha' : a ≤ V)
    (hb : U ≤ b) (hb' : b ≤ V) : Square (wave R B a) (wave R B b) a b := by
  intro x
  let y := B + (x-B)%(2*a*b)
  let z := (x-B)/(2*a*b)
  have hpos : 0 < 2*a*b := by
    have : 0 < a := by omega
    have : 0 < b := by omega
    positivity
  have hy : B ≤ y ∧ y < B+2*a*b := by
    have := Int.emod_nonneg (x-B) hpos.ne'
    have := Int.emod_lt_of_pos (x-B) hpos
    unfold y
    omega
  have hw : 2*a*b+V ≤ Wide V := by
    have := mul_le_mul ha' hb' (by omega) (by omega)
    unfold Wide
    nlinarith
  have he : x = y+2*a*b*z := by
    have := Int.emod_add_mul_ediv (x-B) (2*a*b)
    unfold y z
    omega
  have c₁ (u : ℤ) (hu : 0 ≤ u) (hv : u ≤ V) :
      wave R B a (x+u) ↔ Sign R a (y+u) := by
    rw [he,show y+2*a*b*z+u = y+u+2*a*(b*z) by ring,wave_move]
    exact (s.agree hU ha ha' (by omega) (by omega)).symm
  have c₂ (u : ℤ) (hu : 0 ≤ u) (hv : u ≤ V) :
      wave R B b (x+u) ↔ Sign R b (y+u) := by
    rw [he,show y+2*a*b*z+u = y+u+2*b*(a*z) by ring,wave_move]
    exact (s.agree hU hb hb' (by omega) (by omega)).symm
  have c₃ := c₁ 0 le_rfl (by omega)
  have c₄ := c₂ 0 le_rfl (by omega)
  simp only [add_zero] at c₃ c₄
  rw [c₃,c₄,c₁ b (by omega) hb',c₂ a (by omega) ha']
  unfold Sign
  rw [show y+a+b = y+b+a by omega]
  exact fun h₁ h₂ h₃ => hr.trans (hr.trans h₁ h₃) ((hr.flip (by omega)).mpr h₂)

theorem chart (hr : Line R) : Chart U V (wave R B) :=
  ⟨fun _ h h' => s.turn hU h h',fun _ _ ha ha' hb hb' => s.face hU hr ha ha' hb hb'⟩

end Stable
end Erdos195.Parallel

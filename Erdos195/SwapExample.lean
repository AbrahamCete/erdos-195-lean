import Erdos195.FiniteSwaps

/-! # A prefix with a triple-free completion but no binary completion -/

namespace Erdos195.SwapExample

/-- Only the first three values, in order −2, −1, 2, are significant. -/
def p (x : ℤ) : ℕ :=
  if x = -2 then 0 else if x = -1 then 1 else if x = 2 then 2
  else 3 + if 0 ≤ x then 2*x.natAbs else 2*x.natAbs+1

theorem inj : Function.Injective p := by
  intro x y he
  unfold p at he
  split_ifs at he <;> omega

theorem old {x : ℤ} (h : p x < 3) : x = -2 ∨ x = -1 ∨ x = 2 := by
  unfold p at h
  split_ifs at h <;> omega

theorem order {a b : ℤ} (h : p a < p b) (hb : p b < 3) :
    (a = -2 ∧ b = -1) ∨ (a = -2 ∧ b = 2) ∨ (a = -1 ∧ b = 2) := by
  rcases old (h.trans hb) with rfl | rfl | rfl <;>
    rcases old hb with rfl | rfl | rfl <;> norm_num [p] at *

theorem pairs {x y : ℤ} (h : Demand p 3 x y) :
    (x = 0 ∧ y = 1) ∨ (x = 6 ∧ y = 10) ∨ (x = 5 ∧ y = 8) := by
  have := order h.1 h.2.1
  omega

def e : Preference := fun j r => if j ≠ 0 ∧ r = 0 then 1 else 0

theorem test : SwapTest p 3 e := by
  constructor
  · intro a b hab hbc hc
    rcases order hab (hbc.trans hc) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      norm_num [p] at hc
  intro x y hd
  refine ⟨fun h => by have := pairs hd; have := pairs h; omega,?_⟩
  intro hlt
  rcases pairs hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨FirstBit.zero_one,by decide +kernel⟩
  · have h : code e 10 < code e 6 :=
      (code_split e 2 2 (a := 2) (b := 1) (by decide)).mpr (by decide +kernel)
    exact (lt_asymm h hlt).elim
  · have h : code e 8 < code e 5 :=
      (code_split e 0 0 (a := 8) (b := 5) (by decide)).mpr (by decide +kernel)
    exact (lt_asymm h hlt).elim

theorem strict : TripleCompletion p 3 ∧ ¬ Safe p 3 := by
  refine ⟨test.finish inj,fun h => ?_⟩
  have hc : Conflict p 3 :=
    ⟨⟨-1,2,by decide,by unfold Exposed; decide +kernel⟩,
      ⟨-2,-1,by decide,by unfold Exposed; decide +kernel⟩⟩
  exact conflict_iff.mp hc (AtNodes.root (h.good inj).2)

end Erdos195.SwapExample

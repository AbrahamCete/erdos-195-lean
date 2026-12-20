import Erdos195.FoldTest
import Erdos195.SeparateRays

/-! # A strict separation: the two rays may be clean without a clean tail -/

namespace Erdos195.FoldExample

open Fold

def p (x : ℤ) : ℕ :=
  if x = 0 then 0 else if x = 1 then 1 else if x = -2 then 2
  else 3 + if 0 ≤ x then 2*x.natAbs else 2*x.natAbs+1

def e : Preference := fun k _ => if k = 0 then 1 else 0
def back : Set ℤ := {x | x < 0}

theorem inj : Function.Injective p := by
  intro x y he
  unfold p at he
  split_ifs at he <;> omega

theorem old {x : ℤ} (h : p x < 3) : x = 0 ∨ x = 1 ∨ x = -2 := by
  unfold p at h
  split_ifs at h <;> omega

theorem order {a b : ℤ} (h : p a < p b) (hb : p b < 3) :
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -2) ∨ (a = 1 ∧ b = -2) := by
  rcases old (h.trans hb) with rfl | rfl | rfl <;>
    rcases old hb with rfl | rfl | rfl <;> norm_num [p] at *

theorem pairs {x y : ℤ} (h : Demand p 3 x y) :
    (x = 2 ∧ y = 3) ∨ (x = -4 ∧ y = -6) ∨ (x = -5 ∧ y = -8) := by
  have := order h.1 h.2.1
  omega

theorem test : Fold.Test p 3 e back := by
  refine ⟨?_,?_,?_⟩
  · intro a b hab hbc hc
    rcases order hab (hbc.trans hc) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      norm_num [p] at hc
  · intro x y h
    rcases pairs h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨(code_split e 0 0 (a := 3) (b := 2) (by decide)).mpr
        (by decide +kernel),by change ¬ (3:ℤ) < 0; decide⟩
    · have ht := (code_split e 1 0 (a := -2) (b := -3) (by decide)).mpr (by decide +kernel)
      norm_num at ht
      exact Or.inr ⟨ht,by change (-4:ℤ) < 0; decide⟩
    · have ht := (code_split e 0 0 (a := -5) (b := -8) (by decide)).mpr (by decide +kernel)
      norm_num at ht
      exact Or.inr ⟨ht,by change (-5:ℤ) < 0; decide⟩
  · rintro x b ⟨a,ha,hb,_,_,he,_⟩ hx
    have := old ha
    change x < 0 at hx
    change b < 0
    have h₀ : b ≠ 0 := by rintro rfl; norm_num [p] at hb
    have h₁ : b ≠ 1 := by rintro rfl; norm_num [p] at hb
    omega

theorem strict : (∃ R, Completion p 3 R ∧ CleanRays p 3 R) ∧ ¬ TripleCompletion p 3 := by
  constructor
  · obtain ⟨R,hr,ht⟩ := test.finish inj
    refine ⟨R,hr,?_⟩
    intro a b ha hb hc hs hab hbc
    obtain ⟨_,hx,hy⟩ := triple.mp ⟨(ht a b ha hb).mp hab,(ht _ _ hb hc).mp hbc⟩
    change ¬ a < 0 at hx
    change 2*b-a < 0 at hy
    omega
  · intro hh
    obtain ⟨q,_,h⟩ := hh.test inj
    rcases bit_cases q 0 0 with hq | hq
    · have hlt : code q 2 < code q 3 :=
        (code_split q 0 0 (a := 2) (b := 3) (by decide)).mpr (by rw [hq]; decide)
      have := ((h 2 3 (by unfold Demand; decide +kernel)).2 hlt).2
      norm_num [p] at this
    · have hlt : code q (-5) < code q (-8) :=
        by convert (code_split q 0 0 (a := -5) (b := -8) (by decide)).mpr (by rw [hq]; decide) using 2 <;> norm_num
      have := ((h (-5) (-8) (by unfold Demand; decide +kernel)).2 hlt).2
      norm_num [p] at this

end Erdos195.FoldExample

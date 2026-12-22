import Erdos195.CranePassage

/-! # Two occupied children and the four-anchor obstruction -/

namespace Erdos195.Crane
open Erdos195.Cable Finset

/-- Elements splitting for the first time at depth j. -/
def Fork (j x y : ℕ) :=
  x%3^j = y%3^j ∧ x/3^j%3 ≠ y/3^j%3

variable {j x y z w : ℕ}

theorem Fork.swap (v : Fork j x y) : Fork j y x := ⟨v.1.symm,Ne.symm v.2⟩

theorem Fork.step (v : Fork j x y) :
    ∃ h : ℤ, h%3 ≠ 0 ∧ ((y+1 : ℕ):ℤ) = ↑(x+1 : ℕ)+3^j*h := by
  obtain ⟨u,b⟩ := v
  refine ⟨↑(y/3^j)-↑(x/3^j),by omega,?_⟩
  have g := Nat.mod_add_div x (3^j)
  have f := Nat.mod_add_div y (3^j)
  rw [mul_sub,show (3:ℤ)^j=↑((3:ℕ)^j) by norm_cast,← Nat.cast_mul,← Nat.cast_mul]
  omega

theorem Fork.first (v : Fork (j+1) x y) : x%3 = y%3 := by
  have e := v.1
  rw [pow_succ',Nat.mod_mul,Nat.mod_mul] at e
  omega

theorem Fork.down (v : Fork (j+1) x y) : Fork j (x/3) (y/3) := by
  obtain ⟨u,b⟩ := v
  rw [pow_succ',Nat.mod_mul,Nat.mod_mul] at u
  rw [pow_succ',←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul] at b
  exact ⟨by omega,b⟩

theorem quad (l : Fork j x y) (r : Fork j z w) (b : x%3 ≠ z%3) :
    Start (({x,y,z,w} : Finset ℕ).image (·+1)) ∧ Split (({x,y,z,w} : Finset ℕ).image (·+1)) j := by
  refine ⟨⟨x+1,mem_image.mpr ⟨x,by simp,rfl⟩,
    z+1,mem_image.mpr ⟨z,by simp,rfl⟩,by omega⟩,?_⟩
  intro q h
  obtain ⟨a,g,rfl⟩ := mem_image.mp h
  simp only [mem_insert,mem_singleton] at g
  rcases g with rfl|rfl|rfl|rfl
  · exact ⟨y+1,mem_image.mpr ⟨y,by simp,rfl⟩,l.step⟩
  · exact ⟨x+1,mem_image.mpr ⟨x,by simp,rfl⟩,l.swap.step⟩
  · exact ⟨w+1,mem_image.mpr ⟨w,by simp,rfl⟩,r.step⟩
  · exact ⟨z+1,mem_image.mpr ⟨z,by simp,rfl⟩,r.swap.step⟩

end Erdos195.Crane

import Erdos195.Collision
import Erdos195.RivetHook

/-!
# A second demand using just the two low bits

The obstruction to rescheduling is not the old four itself. Take
a fresh positive in the slow-slow quarter and a far negative in
the slow-fast quarter. Reflecting the latter away from the former
returns to the slow-slow quarter. The opposite batch reads these
two bits in reverse.
-/

namespace Erdos195.Rivet
open Ray

def Fast (e : Preference) (x : ℤ) : Prop := x%2 = bit e 0 0

def Wins (e : Preference) (k : ℕ) (x y : ℤ) : Prop :=
  Split k x y ∧ code e x < code e y

variable {e f : Preference} {x y b c w : ℤ} {k : ℕ}

theorem Wins.change (h : Wins e k x y) (a : e k = f k) : Wins f k x y :=
  ⟨h.1,(h.1.congr a).mp h.2⟩

theorem Wins.reverse (h : Wins e k x y) (a : f k = dual e k) :
    code f (rev y) < code f (rev x) :=
  (h.1.symm.mirror.congr a).mpr (h.1.dual_lt h.2)

theorem wins_zero (a : Fast e x) (g : y%2 ≠ bit e 0 0) : Wins e 0 x y := by
  unfold Fast at a
  have v : x%2 ≠ y%2 := by omega
  refine ⟨⟨0,x,y,by decide,by decide,v,by simp,by simp⟩,?_⟩
  simpa using (code_split e 0 0 v).mpr a

theorem wins_one {i : ℤ} (a : x%2 = i) (g : y%2 = i)
    (u : x/2%2 = bit e 1 i) (v : y/2%2 ≠ bit e 1 i) :
    Wins e 1 x y := by
  have r : x = 2^1*(x/2)+i := by rw [pow_one]; omega
  have t : y = 2^1*(y/2)+i := by rw [pow_one]; omega
  have z : x/2%2 ≠ y/2%2 := by omega
  refine ⟨⟨i,x/2,y/2,by omega,by rw [pow_one]; omega,z,r,t⟩,?_⟩
  exact r.symm ▸ t.symm ▸ (code_split e 1 i z).mpr u

/-- All four ranks being compared are different sites, and the two
new anchors can be selected in *any* four consecutive positions. -/
theorem lanes (a : Fast e b) (g : Fast e c) (M N : ℤ) :
    ∃ x w : ℤ, M < x ∧ x ≤ M+4 ∧ -N-5 ≤ w ∧ w < -N-1 ∧
      Wins e 0 b x ∧ Wins e 0 c w ∧ Wins e 1 w (2*w-x) := by
  let i := 1-bit e 0 0
  let j := bit e 1 i
  have z := bit_cases e 0 0
  have t : j = 0 ∨ j = 1 := bit_cases _ _ _
  let x := M+1 + ((i+2*(1-j)-(M+1))%4)
  let w := -N-2 - ((-N-2-(i+2*j))%4)
  have link : i = 1-bit e 0 0 := rfl
  have x₁ : x%2 = i := by unfold x; omega
  have w₁ : w%2 = i := by unfold w; omega
  refine ⟨x,w,by unfold x; omega,by unfold x; omega,by unfold w; omega,
    by unfold w; omega,wins_zero a (by omega),wins_zero g (by omega),
    wins_one w₁ (by omega) ?_ ?_⟩
  · change w/2%2 = j
    unfold w
    omega
  · change (2*w-x)/2%2 ≠ j
    unfold x w
    omega

end Erdos195.Rivet

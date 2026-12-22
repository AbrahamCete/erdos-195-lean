import Erdos195.KeelRays

/-! # A price for every attempt to block the remote crossing demand -/

namespace Erdos195.Keel

open Erdos195.RayMerge

/-- At the last two sites a specified temporal sign occurs. If the
preceding comparison agrees, this is a genuine mixed-ray demand. -/
def Gate (A : Ray) (s : Bool) (x y : ℕ) :=
  let h := x+y+1
  Sign s (A (x+h)) (A (x+2*h))

def Arrow (A B : Ray) (s : Bool) (x y : ℕ) :=
  if s then Ahead A B x y else Ahead B A y x

/-- The order on the two rays may imply more than a single direct edge. -/
def Across (A B : Ray) (s : Bool) (x y : ℕ) :=
  if s then RayMerge.Demand A B x y else RayMerge.Demand B A y x

variable {A B : Ray} {s : Bool} {K N x y a h z d : ℕ}

theorem Gate.arrow (g : Gate A s x y) (e : Sign s (A x) (A (x+(x+y+1)))) :
    Arrow A B s x y := by
  cases s <;> simp only [Arrow,Gate,Sign,Bool.false_eq_true,↓reduceIte] at g e ⊢
  · right;right
    rw [add_comm y x]
    exact ⟨g,e⟩
  exact Or.inl ⟨e,g⟩

theorem Gate.block (g : Gate A s x y) (ha : Function.Injective A)
    (v : NoCross A B) (hf : Across A B (!s) x y) :
    Sign (!s) (A x) (A (x+(x+y+1))) := by
  have ne := ha.ne (show x ≠ x+(x+y+1) by omega)
  have no : ¬ Sign s (A x) (A (x+(x+y+1))) := by
    intro e
    have e' := g.arrow (B := B) e
    cases s <;> simp only [Across,Arrow,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,↓reduceIte] at hf e'
    · exact noCross_iff.mp v _ _ hf e'.demand
    exact noCross_iff.mp v _ _ e'.demand hf
  cases s <;> simp only [Sign,Bool.not_false,Bool.not_true,Bool.false_eq_true,
    ↓reduceIte] at no ⊢ <;> omega

/-- x is on A and y is on B. In the full line the four coordinates
are -1-y, x, x+h, x+2h, where the actual step h is a multiple of d. -/
def first (a d z : ℕ) := z+a*d

def other (a h d z : ℕ) := h*d-(first a d z+1)

theorem Frame.bounds (f : Frame K N a h) (hz : z < d) :
    let x := first a d z
    let y := other a h d z
    d ≤ x ∧ K*(x+1) ≤ y ∧ x+y+1 = h*d ∧ x+2*(h*d) < (N+1)*d := by
  obtain ⟨u,v,w⟩ := f
  have lo : d ≤ a*d := Nat.le_mul_of_pos_left _ u
  have hi : first a d z+1 ≤ (a+1)*d := by unfold first;rw [add_mul,one_mul];omega
  have b : (K+1)*(first a d z+1) ≤ h*d := (Nat.mul_le_mul_left (K+1) hi).trans (by
    rw [←mul_assoc];exact Nat.mul_le_mul_right d v)
  have c := Nat.mul_le_mul_right d w
  rw [add_mul,one_mul] at b
  rw [add_mul,mul_assoc] at c
  unfold other first at *
  rw [add_mul,one_mul]
  omega

theorem Frame.gate (f : Frame K N a h) (hz : z < d)
    (sg : Sign s (A (z+(a+h)*d)) (A (z+(a+2*h)*d))) :
    Gate A s (first a d z) (other a h d z) := by
  unfold Gate
  dsimp only
  rw [(f.bounds hz).2.2.1]
  unfold first
  simpa only [add_mul,mul_assoc,add_assoc] using sg

end Erdos195.Keel

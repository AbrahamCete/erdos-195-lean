import Erdos195.RippleSign

/-!
# Five-site rank test: two overlapping squares

The test J uses only three-coordinate functions. On four distinct
adjacent comparisons the two squares control the comparison of the
endpoints, since the four signs add to an even integer. The proof
does not require distinct labels at non-neighbouring sites.
-/

namespace Erdos195.Ripple
noncomputable section

variable {α : Type*} [LinearOrder α]

def w (u : α → ℝ) (a b : α) : ℝ := u b - u a - s a b
def H (u : α → ℝ) (a b : α) : ℝ := 2*s a b*(u b-u a) - (u b-u a)^2
def P (u : α → ℝ) (a b c : α) : ℝ := -H u a b - 2*s a b*s b c
def X (u : α → ℝ) (a b c : α) : ℝ := 2*w u a b*u c
def Y (u : α → ℝ) (a b c : α) : ℝ := 2*s a b*u c

def J (u : α → ℝ) (a b c d : α) : ℝ :=
  P u a b c + P u d c b + X u a b d - X u a b c - Y u c d b + Y u c d a

def errorCount (a b c d e : α) : ℝ := tie a b + tie b c + tie c d + tie d e

variable (u : α → ℝ) (a b c d e : α)

theorem identity :
    J u a b c d + residue (s a b) (s b c) (s c d) = (w u a b + w u c d)^2 := by
  unfold J P H X w Y residue
  rw [flip c d, flip b c]
  ring

theorem floor_J : -8 ≤ J u a b c d := by
  linarith only [identity u a b c d, residue_le a b c d, sq_nonneg (w u a b + w u c d)]

private theorem even_slack {x y z r v : ℝ}
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hz : z = 1 ∨ z = -1) (hr : r = 1 ∨ r = -1)
    (hv : v = 1 ∨ v = -1 ∨ v = 0) :
    0 ≤ 2*(x+y+z+r-v)^2 - 3*v^2 + 1 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    rcases hz with rfl|rfl <;> rcases hr with rfl|rfl <;>
    rcases hv with rfl|rfl|rfl <;> norm_num

private theorem combine (g t v A B : ℝ) (h : A+B = g-t)
    (p : 0 ≤ 2*(t-v)^2 - 3*v^2 + 1) :
    2*v*g - g^2 ≤ 4*(A^2+B^2) + 1/3 := by
  have E : 3*(4*(A^2+B^2) + 1/3 - (2*v*g-g^2)) =
      6*(A-B)^2 + (3*g-2*t-v)^2 + (2*(t-v)^2-3*v^2+1) := by
    have H : t = g-(A+B) := by linarith only [h]
    rw [H]
    ring
  linarith only [E,sq_nonneg (A-B),sq_nonneg (3*g-2*t-v),p]

theorem clean_energy (f : Free a b c d) (g : Free b c d e)
    (ab : a ≠ b) (bc : b ≠ c) (cd : c ≠ d) (de : d ≠ e) :
    H u a e ≤ 4*(J u a b c d + J u b c d e) + 1/3 := by
  have h := identity u a b c d
  have k := identity u b c d e
  rw [residue_eq f ab bc cd,add_zero] at h
  rw [residue_eq g bc cd de,add_zero] at k
  rw [h,k]
  apply combine _ (s a b + s b c + s c d + s d e)
  · unfold w; ring
  · exact even_slack (sign_ne ab) (sign_ne bc) (sign_ne cd) (sign_ne de) (sign_mem a e)

theorem energy (f : Free a b c d) (g : Free b c d e) :
    H u a e ≤ 4*(J u a b c d + J u b c d e) + 1/3 + 68*errorCount a b c d e := by
  have L := tie_nn a b
  have M := tie_nn b c
  have N := tie_nn c d
  have O := tie_nn d e
  by_cases q : a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ e
  · obtain ⟨ab,bc,cd,de⟩ := q
    unfold errorCount
    linarith only [L,M,N,O,clean_energy u a b c d e f g ab bc cd de]
  have z : 1 ≤ errorCount a b c d e := by
    unfold errorCount
    push Not at q
    by_cases h : a = b
    · have : tie a b = 1 := by simp [tie,h]
      linarith
    by_cases i : b = c
    · have : tie b c = 1 := by simp [tie,i]
      linarith
    by_cases j : c = d
    · have : tie c d = 1 := by simp [tie,j]
      linarith
    have : tie d e = 1 := by simp [tie,q h i j]
    linarith
  have cap : H u a e ≤ 1 := by
    unfold H
    rcases sign_mem a e with h|h|h <;> rw [h] <;>
      linarith only [sq_nonneg (u e-u a-1),sq_nonneg (u e-u a+1),sq_nonneg (u e-u a)]
  linarith only [z,cap,floor_J u a b c d,floor_J u b c d e]

end
end Erdos195.Ripple

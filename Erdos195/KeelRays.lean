import Erdos195.KeelResonance

/-! # Both temporal signs just below the double on every affine ray -/

namespace Erdos195.Keel

open Erdos195.RayMerge

/-- Only one pair is prescribed; its two predecessors are part of the frame. -/
def Frame (K N a h : ℕ) := 0 < a ∧ (K+1)*(a+1) ≤ h ∧ a+2*h ≤ N

def Sign (s : Bool) (x y : ℕ) := if s then x < y else y < x

def covers (K N : ℕ) := ∀ {r}, Chart r →
  ∃ a h : ℕ, Frame K N a h ∧ r (a+2*h) (a+h)

variable {A : Ray} {K N d a h : ℕ} {p : Ranking}

theorem finite (K : ℕ) : ∃ N : ℕ, 0 < N ∧ covers K N := by
  obtain ⟨N,hn,f⟩ := window (2*K+4)
  refine ⟨N,hn,fun v => ?_⟩
  obtain ⟨u,w,⟨hl,hu,hk⟩,hw,b⟩ := f v
  refine ⟨2*u-w,w-u,⟨by omega,?_,by omega⟩,?_⟩
  · have := Nat.mul_le_mul_left K (show 1 ≤ 2*u-w by omega)
    rw [add_mul _ 4] at hk
    rw [add_mul,mul_add K]
    rw [mul_assoc] at hk
    omega
  rw [show 2*u-w+2*(w-u)=w by omega,show 2*u-w+(w-u)=u by omega]
  exact b

theorem chart (ha : Function.Injective A) (ca : RayMerge.Clean A) (s : Bool) :
    Chart (fun i j => Sign s (A j) (A i)) := by
  cases s <;> simp only [Sign, Bool.false_eq_true, ↓reduceIte]
  · refine ⟨fun x y => lt_trans x y,fun x y => lt_asymm x y,
      fun ne => lt_or_gt_of_ne (ha.ne ne),?_⟩
    intro a b c d _ h g
    exact ca a b c d (by omega) (by omega)
  refine ⟨fun x y => lt_trans y x,fun x y => lt_asymm x y,
    fun ne => lt_or_gt_of_ne (ha.ne ne.symm),?_⟩
  intro a b c d _ h g x y z
  exact ca d c b a (by omega) (by omega) z y x

theorem covers.ray (f : covers K N) (ha : Function.Injective A) (ca : RayMerge.Clean A)
    (s : Bool) (z : ℕ) (hd : 0 < d) :
    ∃ a h : ℕ, Frame K N a h ∧ Sign s (A (z+(a+h)*d)) (A (z+(a+2*h)*d)) := by
  apply f (r := fun i j => Sign s (A (z+j*d)) (A (z+i*d)))
  refine (chart (A := fun i => A (z+i)) ?_ ?_ s).zoom hd
  · intro i j e
    exact Nat.add_left_cancel (ha e)
  intro i j k l x y
  exact ca _ _ _ _ (by omega) (by omega)

theorem covers.line (f : covers K N) (hp : Function.Injective p) (h4 : FourFree p)
    (s : Bool) (z : ℤ) {t : ℤ} (ht : t ≠ 0) :
    ∃ a h : ℕ, Frame K N a h ∧ Sign s (p (z+(a+h:ℕ)*t)) (p (z+(a+2*h:ℕ)*t)) := by
  apply f (r := fun i j => Sign s (p (z+j*t)) (p (z+i*t)))
  apply chart (A := fun i => p (z+i*t)) _ _ s
  · intro i j e
    exact_mod_cast mul_right_cancel₀ ht (add_left_cancel (hp e))
  intro i j k l x y
  have a : (i:ℤ)+k=j+j := by exact_mod_cast x
  have b : (j:ℤ)+l=k+k := by exact_mod_cast y
  have u := h4 (z+i*t) (z+j*t)
  rw [show 2*(z+j*t)-(z+i*t)=z+k*t by linear_combination -t*a,
    show 3*(z+j*t)-2*(z+i*t)=z+l*t by linear_combination -2*t*a-t*b] at u
  exact u

end Erdos195.Keel

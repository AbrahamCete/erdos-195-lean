import Erdos195.HelmMoor

/-! # Clearing an upper-three cone on the integers, without passing to a submesh -/

namespace Erdos195.Yard
open Erdos195.Helm Erdos195.Spar Erdos195.RayMerge

/-- A missing reversal above three, only on the indicated tail. -/
def Open (K T : ℕ) (A : Ray) :=
  ∀ {x y : ℕ}, T ≤ x → Wide K x y → A x < A y

/-- Axis at the omitted site -1. Only positive arguments are tested. -/
def clock (A : Ray) (t : ℕ) := A (t-1)

variable {A : Ray} {K T x y e w h : ℕ}

theorem Open.step (g : Open K T A) (p : 0 < K) (l : T < x)
    (b : K*(3+w) < x) : clock A x < clock A (3*x+w) := by
  have v := Nat.le_mul_of_pos_left (3+w) p
  apply g (by omega)
  refine ⟨by omega,by omega,?_⟩
  rw [show 3*x+w-1-3*(x-1)=2+w by omega]
  rw [mul_add,mul_comm K 3] at b
  rw [mul_add,mul_comm K 2]
  omega

/-- The extra width of a product interval increases at every scale:
its width divided by 3^n grows at least linearly in n. -/
def target (x n w : ℕ) := 3^n*x+w

theorem Open.spread (g : Open K T A) (p : 0 < K) (l : T < x)
    (b : K*(3+3*h) < x) (n : ℕ) :
    ∀ w : ℕ, w ≤ n*(3^n*h) → clock A x ≤ clock A (target x n w) ∧
      (0 < n → clock A x < clock A (target x n w)) := by
  induction n with
  | zero =>
    intro w hw
    simp [target,show w = 0 by simpa using hw]
  | succ n ih =>
    intro w hw
    let j := min (n*(3^n*h)) (w/3)
    let e := w-3*j
    have q : 3*j ≤ w := by unfold j;omega
    have r : e ≤ 3^n*(3*h) := by
      rw [show (n+1)*(3^(n+1)*h) = 3*(n*(3^n*h))+3^n*(3*h) by
        rw [pow_succ];ring] at hw
      have hh := Nat.le_mul_of_pos_left (3*h) (show 0<3^n by positivity)
      by_cases hh0 : h = 0
      · subst h;simp at hw;unfold e;omega
      unfold e j;omega
    have u := (ih j (min_le_left ..)).1
    have z : 0 < 3^n := by positivity
    have tx : x ≤ target x n j := (Nat.le_mul_of_pos_left x z).trans (by unfold target;omega)
    have cost : K*(3+e) < target x n j := by
      have ee : 3+e ≤ 3^n*(3+3*h) := by
        rw [mul_add];have := Nat.le_mul_of_pos_left 3 z;omega
      calc
        _ ≤ K*(3^n*(3+3*h)) := by gcongr
        _ = 3^n*(K*(3+3*h)) := by ring
        _ < 3^n*x := by gcongr
        _ ≤ _ := Nat.le_add_right ..
    have link : 3*target x n j+e = target x (n+1) w := by
      unfold target e
      rw [pow_succ',mul_add,mul_assoc]
      omega
    have a := u.trans_lt (g.step p (l.trans_le tx) cost)
    rw [link] at a
    exact ⟨a.le,fun _ => a⟩

end Erdos195.Yard

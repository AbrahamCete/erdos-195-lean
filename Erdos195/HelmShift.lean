import Erdos195.HelmWindow

/-! # Exact doubling on every sufficiently large mesh with a specified exterior anchor -/

namespace Erdos195.Helm
open Erdos195.Keel Erdos195.Mast Erdos195.RayMerge

variable {A : Ray} {M T y d : ℕ}

def shift (A : Ray) (d y j : ℕ) := A (d*j-y)

theorem shift_injective (a : Function.Injective A) (p : y < d) :
    Function.Injective (shift A d y) := by
  intro i j e
  have l := a e
  have u : i < j → d*i-y < d*j-y := by
    intro h
    have := Nat.mul_le_mul_left d (show i+1 ≤ j by omega)
    rw [mul_add,mul_one] at this
    omega
  have v : j < i → d*j-y < d*i-y := by
    intro h
    have := Nat.mul_le_mul_left d (show j+1 ≤ i by omega)
    rw [mul_add,mul_one] at this
    omega
  omega

theorem shift_clean (f : OneWay A) (p : y < d) : OneWay (shift A d y) := by
  intro a b c e ap ab b1 c1
  have dp : 0 < d := by omega
  have s := Nat.le_mul_of_pos_right d ap
  have t := Nat.mul_lt_mul_of_pos_left ab dp
  have u := Nat.mul_lt_mul_of_pos_left (show b<c by omega) dp
  have v := Nat.mul_lt_mul_of_pos_left (show c<e by omega) dp
  have b2 := congrArg (d*·) b1
  have c2 := congrArg (d*·) c1
  rw [mul_add,mul_left_comm d 2] at b2 c2
  exact f (a := d*a-y) (b := d*b-y) (c := d*c-y) (d := d*e-y)
    (by omega) (by omega) (by omega) (by omega)

theorem shift_far (h : Far M T A) (p : 0 < M) (l : y+T ≤ d) (r : y ≤ d) :
    Far (2*M) 1 (shift A d y) := by
  intro x z xp e
  have g : d ≤ d*x := Nat.le_mul_of_pos_right d xp
  have v := Nat.mul_le_mul_left d e
  rw [show d*(2*M*x)=2*(M*(d*x)) by ring] at v
  have w := Nat.le_mul_of_pos_left (d*x) p
  apply h (show T ≤ d*x-y by omega)
  exact (Nat.mul_le_mul_left M (Nat.sub_le (d*x) y)).trans (by omega)

/-- A single constant H works for all shifts and meshes.  The returned
inversion is exact, with both endpoints on the ray from -y of step d. -/
theorem reverse (M : ℕ) (p : 0 < M) :
    ∃ H, 0 < H ∧ ∀ {A : Ray} {T y d : ℕ}, OneWay A → Function.Injective A →
      Far M T A → y < d → y+T ≤ d →
      ∃ j : ℕ, 0 < j ∧ j ≤ H ∧ A (2*d*j-y) < A (d*j-y) := by
  obtain ⟨H,z,g⟩ := window (2*M) (by omega)
  refine ⟨H,z,?_⟩
  intro A T y d a b h k l
  obtain ⟨j,s,t,e⟩ := g (shift_clean a k) (shift_injective b k) (shift_far h p l k.le)
  unfold shift at e
  rw [show d*(2*j)=2*d*j by ring] at e
  exact ⟨j,s,t,e⟩

end Erdos195.Helm

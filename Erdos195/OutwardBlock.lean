import Erdos195.OutwardRow

/-! # Exact occupancy inequalities between successive spatial octaves -/

namespace Erdos195.Outward

open Finset

variable {p : Ranking} {X W M a b m : ℕ}

theorem mass_add (p : Ranking) (T a u v : ℕ) :
    mass p T a (u+v) = mass p T a u + mass p T (a+u) v := by
  simp only [mass,sum_range_add,add_assoc]

theorem mass_bound (p : Ranking) (T a w : ℕ) : mass p T a w ≤ w := by
  calc
    _ ≤ ∑ _i ∈ range w, 1 := sum_le_sum (fun _ _ => by split <;> omega)
    _ = _ := by simp

theorem stride (hp : Function.Injective p) (h : Against p) (g : Gap p X W)
    (hw : W ≤ X) (hm : M = 2^m) (hc : 524288*M ≤ W)
    (ha : 2*X ≤ a) (ha' : a+b*M ≤ 8*X) (T : ℕ) :
    mass p T a M ≤ mass p T (a+b*M) M + b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul,← add_assoc a (b*M) M] at ha' ⊢
    have := ih (by omega)
    have := row hp h g hw hm hc (show 2*X ≤ a+b*M by omega) (by omega) T
    omega

theorem strip (hp : Function.Injective p) (h : Against p) (g : Gap p X W)
    (hw : W ≤ X) (hm : M = 2^m) (hc : 524288*M ≤ W)
    (ha : 2*X ≤ a) {j : ℕ} (ha' : a+j*M+b*M ≤ 8*X) (T : ℕ) :
    mass p T a (j*M) ≤ mass p T (a+b*M) (j*M) + j*b := by
  induction j with
  | zero => simp [mass]
  | succ j ih =>
    rw [Nat.succ_mul] at ha'
    rw [Nat.succ_mul,Nat.succ_mul,mass_add,mass_add _ _ (a+b*M),
      show a+b*M+j*M = a+j*M+b*M by omega]
    have := ih (by omega)
    have := stride hp h g hw hm hc (show 2*X ≤ a+j*M by omega)
      (b := b) (by omega) T
    omega

/-- Compare each source row to its two translates in the next octave. -/
theorem octave (hp : Function.Injective p) (h : Against p) (g : Gap p X W)
    (hw : W ≤ X) (hm : M = 2^m) (hc : 524288*M ≤ W)
    {r : ℕ} (hr : r*M = 2*X) (T : ℕ) :
    2*mass p T (2*X) (2*X) ≤ mass p T (4*X) (4*X) + 3*r*r := by
  have h₁ := strip hp h g hw hm hc (a := 2*X) le_rfl (j := r) (b := r)
    (by omega) T
  have h₂ := strip hp h g hw hm hc (a := 2*X) le_rfl (j := r) (b := 2*r)
    (by rw [mul_assoc]; omega) T
  rw [hr,show 2*X+2*X = 4*X by omega] at h₁
  rw [hr,mul_assoc,hr,show 2*X+2*(2*X) = 6*X by omega,
    show r*(2*r) = 2*(r*r) by ring] at h₂
  have he := mass_add p T (4*X) (2*X) (2*X)
  rw [show 2*X+2*X = 4*X by omega,show 4*X+2*X = 6*X by omega] at he
  rw [mul_assoc 3]
  omega

end Erdos195.Outward

import Erdos195.KeelSquare

/-! # From a square of dilations and shifts to independent ray endpoints -/

namespace Erdos195.Keel

def side (N k : ℕ) := 2*(N.factorial*k)+1

def center (N k e z : ℕ) := z+e*(N.factorial*k)

variable {a h d z e K N i j k : ℕ}

theorem middle (N k : ℕ) : N.factorial*k < side N k := by unfold side;omega

/-- The determinant of the endpoint map is h. Multiplying both desired
increments by N! permits a common stride even when the frames differ. -/
theorem Frame.pull (f : Frame K N a h) (hd : center N k e z < d)
    (hi : i < k) (hj : j < k) :
    ∃ u v : ℕ, u < side N k ∧ v < side N k ∧
      first a (d+e*u) (z+e*v) = first a d (center N k e z) + e*N.factorial*i ∧
      other a h (d+e*u) (z+e*v) = other a h d (center N k e z) + e*N.factorial*j := by
  have t := f.2.1
  have hl := f.2.2
  rw [add_mul,one_mul] at t
  obtain ⟨q,hq⟩ := Nat.dvd_factorial (show 0<h by omega) (show h≤N by omega)
  let u := q*(i+j)
  let v := N.factorial*k + N.factorial*i - a*u
  have eq : h*u = N.factorial*(i+j) := by unfold u;rw [hq,mul_assoc]
  have hi' := Nat.mul_le_mul_left N.factorial hi.le
  have hj' := Nat.mul_le_mul_left N.factorial hj.le
  rw [mul_add] at eq
  have ua : a*u ≤ h*u := Nat.mul_le_mul_right _ (by omega)
  have uh := Nat.le_mul_of_pos_left u (show 0<h by omega)
  have vs : v+a*u=N.factorial*k + N.factorial*i := Nat.sub_add_cancel (by omega)
  have fst : first a (d+e*u) (z+e*v) =
      first a d (center N k e z) + e*N.factorial*i := by
    unfold first center
    linarith only [congrArg (e*·) vs]
  refine ⟨u,v,by unfold side;omega,by unfold side;omega,fst,?_⟩
  apply Nat.sub_eq_of_eq_add
  rw [fst]
  have p := (f.bounds hd).2.2.1
  linarith only [p,congrArg (e*·) eq]

end Erdos195.Keel

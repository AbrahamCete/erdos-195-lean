import Erdos195.RippleOrbit

/-!
# An arithmetic progression of non-resonant radii

Use a sufficient divisibility condition, avoiding the need to find
primes or to factor any enormous integer. The conclusion about Long
can instead be used with any independent certificate of long orbits.
-/

namespace Erdos195.Ripple
open Finset
noncomputable section

variable {N m : ℕ}

theorem double_perm (e : N = 2*m+1) : Function.Bijective ((2 : ZMod N) * ·) := by
  have E : (2 : ZMod N)*(m+1) = 1 := by
    have H : (2 : ZMod N)*m + 1 = 0 := by
      simpa only [e,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
        (ZMod.natCast_self N)
    linear_combination H
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun x => ((m:ZMod N)+1)*x,fun x => ?_,fun x => ?_⟩
  all_goals dsimp only
  · rw [mul_left_comm,← mul_assoc,E,one_mul]
  · rw [← mul_assoc,E,one_mul]

/-- Every multiple of this fixed integer is an admissible radius. -/
def lattice (h : ℕ) : ℕ := ∏ i ∈ range h, (2^(i+1)-1)

theorem lattice_pos (h : ℕ) : 0 < lattice h :=
  prod_pos fun i _ => Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by decide))

private theorem fixed_zero {r : ZMod N} {k : ℕ}
    (e : N = 2*m+1) (div : 2^k-1 ∣ m) (h : (2 : ZMod N)^k*r = r) : r = 0 := by
  have t : (((2^k-1:ℕ) : ZMod N))*r = 0 := by
    rw [Nat.cast_sub (show 1 ≤ (2:ℕ)^k from Nat.one_le_pow _ _ (by decide)),
      Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,sub_mul,h,one_mul,sub_self]
  obtain ⟨a,ha⟩ := div
  have u : (m:ZMod N)*r = 0 := by
    rw [ha,Nat.cast_mul,mul_comm _ (a:ZMod N),mul_assoc,t,mul_zero]
  have z : ((2*m+1:ℕ) : ZMod N)*r = 0 := by rw [← e,ZMod.natCast_self,zero_mul]
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,add_mul,mul_assoc,
    u,mul_zero,one_mul,zero_add] using z

private theorem powers_inj {i : ℕ} (e : N = 2*m+1) :
    Function.Injective (fun r : ZMod N => 2^i*r) := by
  induction i with
  | zero => intro x y h; simpa using h
  | succ i ih =>
    intro x y h
    dsimp only at h
    rw [pow_succ',mul_assoc,mul_assoc] at h
    exact ih ((double_perm e).injective h)

theorem long_of_div (e : N = 2*m+1)
    (div : ∀ k : ℕ, 0 < k → k < horizon → 2^k-1 ∣ m) :
    Long (2 : ZMod N) := by
  intro r hr
  have diff {i j : ℕ} (lt : i < j) (b : j < horizon)
      (h : (2:ZMod N)^i*r = 2^j*r) : False := by
    have H : (2:ZMod N)^(j-i)*r = r := by
      apply powers_inj (i := i) e
      dsimp only
      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le lt.le,h]
    exact hr (fixed_zero e (div (j-i) (by omega) (by omega)) H)
  intro i hi j hj eq
  rcases lt_trichotomy i j with l|l|l
  · exact (diff l (mem_range.mp hj) eq).elim
  · exact l
  · exact (diff l (mem_range.mp hi) eq.symm).elim

theorem long_of_lattice (e : N = 2*m+1) (d : lattice horizon ∣ m) :
    Long (2 : ZMod N) := by
  apply long_of_div e
  intro k a b
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  exact dvd_trans (dvd_prod_of_mem (fun j => (2:ℕ)^(j+1)-1)
    (mem_range.mpr (show i < horizon by omega))) d

end
end Erdos195.Ripple

import Erdos195.BoomGuard

/-! # Two branches with exactly commensurate growth -/

namespace Erdos195.Boom
open Erdos195.Keel Erdos195.Mast

variable {M H N t z : ℕ} {r : ℕ → ℕ → Prop}

/-- At each step spend either zero or one part of a linearly changing
mantissa. The total price of changing 3 to 2 is N propagations. -/
def path (N z c i : ℕ) := (3*N-c*i)*(3^i*z)

theorem Fence.path (f : Fence M H r) (budget : 16*M ≤ N) (hz : 0 < z)
    (b : High r (3*N*z)) (cap : 1+2*(3*N*z*3^N) ≤ H) (c : ℕ) (hc : c ≤ 1) :
    ∀ i : ℕ, i ≤ N → High r (Boom.path N z c i) := by
  intro i hi
  induction i with
  | zero => simpa only [Boom.path,pow_zero,one_mul,mul_zero,Nat.sub_zero] using b
  | succ i ih =>
    have ci : c*i ≤ i := by simpa using Nat.mul_le_mul_right i hc
    let V := 3^i*z
    have vp : 0<V := by unfold V;positivity
    let e := 3*c*V
    have debt : 8*M*(e+1) ≤ Boom.path N z c i := by
      have small : e+1 ≤ 4*V := by
        have h := Nat.mul_le_mul_right V (show 3*c≤3 by omega)
        unfold e
        omega
      calc
        _ ≤ 8*M*(4*V) := Nat.mul_le_mul_left _ small
        _ = 32*M*V := by ring
        _ ≤ _ := Nat.mul_le_mul_right V (by omega)
    have link : Boom.path N z c (i+1)+e = 3*Boom.path N z c i := by
      have m : 3*N-c*(i+1)+c = 3*N-c*i := by rw [mul_add,mul_one];omega
      unfold Boom.path e V
      rw [pow_succ,←m]
      ring
    have up : Boom.path N z c (i+1) ≤ 3*N*z*3^N := by
      unfold Boom.path
      rw [show 3*N*z*3^N=3*N*(3^N*z) by ring]
      gcongr;omega
    exact f.carry debt link (by omega) (ih (by omega))

theorem Fence.fork (f : Fence M H r) (budget : 16*M ≤ N) (ht : 0 < t)
    (div : 3*N ∣ t) (b : High r t) (cap : 1+2*(t*3^N) ≤ H) :
    High r (t*(2*3^(N-1))) ∧ High r (t*(3*3^(N-1))) := by
  have p := f.pos
  have e : 3^N = 3*3^(N-1) := by
    conv => lhs;rw [show N=N-1+1 by omega,pow_succ']
  obtain ⟨z,rfl⟩ := div
  have y := Nat.pos_of_mul_pos_left ht
  have u := f.path budget y b cap 1 le_rfl N le_rfl
  have v := f.path budget y b cap 0 (by decide) N le_rfl
  unfold Boom.path at u v
  constructor
  · rw [show 3*N-1*N=2*N by omega,e] at u
    rwa [show 3*N*z*(2*3^(N-1))=2*N*(3*3^(N-1)*z) by ring]
  rw [zero_mul,Nat.sub_zero,e] at v
  rwa [show 3*N*z*(3*3^(N-1))=3*N*(3*3^(N-1)*z) by ring]

end Erdos195.Boom

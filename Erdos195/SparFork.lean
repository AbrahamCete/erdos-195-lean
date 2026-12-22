import Erdos195.SparGate

/-! # Positive perturbed triplings with exactly commensurate growth -/

namespace Erdos195.Spar
open Erdos195.Keel Erdos195.Mast Erdos195.Boom

variable {M H N t z : ℕ} {r : ℕ → ℕ → Prop}

def path (N z c i : ℕ) := (3*N+c*i)*(3^i*z)

theorem Gate.path (f : Gate M H r) (budget : 32*M ≤ N) (hz : 0 < z)
    (b : Rises (axis r) (3*N*z)) (cap : 2*(6*N*(3^N*z)) ≤ H)
    (c : ℕ) (hc : c ≤ 3) :
    ∀ i : ℕ, i ≤ N → Rises (axis r) (Spar.path N z c i) := by
  intro i hi
  induction i with
  | zero => simpa only [Spar.path,pow_zero,one_mul,mul_zero,add_zero] using b
  | succ i ih =>
    let V := 3^i*z
    have vp : 0<V := by unfold V;positivity
    let e := 3*c*V
    have debt : 8*M*(e+1) ≤ Spar.path N z c i := by
      have small : e+1 ≤ 10*V := by
        have h := Nat.mul_le_mul_right V (show 3*c≤9 by omega)
        unfold e
        omega
      calc
        _ ≤ 8*M*(10*V) := Nat.mul_le_mul_left _ small
        _ = 80*M*V := by ring
        _ ≤ _ := Nat.mul_le_mul_right V (by omega)
    have link : Spar.path N z c (i+1) = 3*Spar.path N z c i + e := by
      unfold Spar.path e V
      rw [pow_succ]
      ring
    have up : Spar.path N z c (i+1) ≤ 6*N*(3^N*z) := by
      have := Nat.mul_le_mul hc hi
      unfold Spar.path
      gcongr;omega
    exact f.carry debt link (by omega) (ih (by omega))

theorem Gate.drive (f : Gate M H r) (budget : 32*M ≤ N) :
    Drive (3*N) (2*3^(N-1)) (2*M) H (axis r) := by
  have p := f.pos
  refine ⟨by omega,by positivity,axis_order f.line,?_,?_,?_⟩
  · intro x y le a b
    rw [mul_assoc] at a
    have q := Nat.le_mul_of_pos_left x p
    have g := f.far (x := x-1) (y := y-1) (by omega)
      (by rw [Nat.mul_sub,mul_one];omega) (by omega)
    exact (axis_iff (by omega) (by omega)).mpr g
  · intro t h e q
    exact f.fall (by omega) (by omega) q
  intro t h d q c
  obtain ⟨z,rfl⟩ := d
  have y := Nat.pos_of_mul_pos_left h
  have e : 3^N = 3*3^(N-1) := by
    conv => lhs;rw [show N=N-1+1 by omega,pow_succ']
  have cap : 2*(6*N*(3^N*z)) ≤ H := by
    rw [e]
    linarith only [c,Nat.zero_le (N*z*3^(N-1))]
  have u := f.path budget y q cap 1 (by decide) N le_rfl
  have v := f.path budget y q cap 3 le_rfl N le_rfl
  unfold Spar.path at u v
  rw [e] at u v
  constructor
  · convert u using 1
    ring
  convert v using 1
  ring

theorem impossible (M : ℕ) (hp : 0 < M) :
    ∃ H : ℕ, 0 < H ∧ ∀ {r : ℕ → ℕ → Prop}, Gate M H r → False := by
  let N := 32*M
  obtain ⟨H,p,w⟩ := halt (3*N) (2*3^(N-1)) (2*M) (by unfold N;omega) (by positivity)
  exact ⟨H,p,fun f => w (f.drive le_rfl)⟩

end Erdos195.Spar

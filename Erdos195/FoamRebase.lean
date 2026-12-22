import Erdos195.FoamFan

/-! # Changing mesh without losing a common endpoint -/

namespace Erdos195.Foam
open Erdos195.Cable Erdos195.Crane Finset

variable {s : Finset ℕ} {k D q r m M L Q T : ℕ} {P : ℕ → Prop} {A f : ℕ → ℕ}

variable {d a z : ℕ}

theorem divide (p : 0 < d) (w : a+z = d*q) (e : r%(d*M)=a%(d*M)) :
    ∃ b : ℕ, d*b=r+z ∧ b%M=q%M := by
  have v := Nat.mod_add_div r (d*M)
  have h := Nat.mod_add_div a (d*M)
  let i := r/(d*M)
  let j := a/(d*M)
  have eq : r+z+d*(M*j)=d*q+d*(M*i) := by
    unfold i j
    rw [←mul_assoc,←mul_assoc]
    omega
  have t : d ∣ r+z := by
    have := dvd_mul_right d (q+M*i)
    rw [mul_add,←eq] at this
    exact (Nat.dvd_add_iff_left (dvd_mul_right d (M*j))).mpr this
  obtain ⟨b,hb⟩ := t
  rw [hb,←mul_add,←mul_add] at eq
  have l := congrArg (·%M) (Nat.eq_of_mul_eq_mul_left p eq)
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at l
  exact ⟨b,hb.symm,l⟩

theorem Fan.rebase (v : Fan (fun i => A (z+d*i)) k M q)
    (p : 0 < d) (h : a+z = d*q) : Fan A k (d*M) a := by
  intro Q j
  apply v (Q+z)
  refine (j.pull p z).mono ?_
  rintro i ⟨T,l,w⟩
  refine ⟨T,l,fun r low e => ?_⟩
  obtain ⟨b,f,c⟩ := divide p h e
  have := Nat.le_mul_of_pos_left b p
  obtain ⟨n,⟨t,s,x,u⟩,v⟩ := w b (by omega) c
  have := Nat.mul_lt_mul_of_pos_left s p
  refine ⟨z+d*n,⟨d*t,by omega,?_,?_⟩,v⟩
  · rw [mul_left_comm,x,mul_add,f];omega
  rw [add_assoc z,←mul_add,u]

theorem scale (a : Function.Injective A) (p : 0 < d) (z : ℕ) :
    Function.Injective (fun i => A (z+d*i)) :=
  fun _ _ e => Nat.eq_of_mul_eq_mul_left p (Nat.add_left_cancel (a e))

theorem Fan.chart {x : ℕ} (p : a < d)
    (v : Fan (fun i => A (d-1-a+d*i)) k M (x+1)) :
    Fan A k (d*M) (a+d*x+1) := by
  apply v.rebase (by omega)
  rw [mul_add,mul_one];omega

end Erdos195.Foam

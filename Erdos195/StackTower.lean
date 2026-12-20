import Erdos195.StackCross

/-! # A split rule that may be changed at every height

Only positive pairs are tested in this file. The coordinates retain
absolute height when passing to a child; the residues are local.
-/

namespace Erdos195.Stack

open Beacon

def Hit (p : Ranking) (u : ℤ → ℤ) (V R j : ℤ) (Q : ℤ → Prop) (a b : ℤ) :=
  a%2=j ∧ b%2≠j ∧ V ≤ u a ∧ R*u a ≤ u b ∧ Q (u b) ∧ ¬Safe p a b

def Shell (H U : ℤ) := fun x => H ≤ x ∧ x ≤ U

structure Narrow (R H U : ℤ) : Prop where
  pos : 1 ≤ H
  le : H ≤ U
  width : R*(U-H) ≤ 16*H

def Local (K : ℕ) (p : Ranking) (u : ℤ → ℤ) (V R : ℤ) :=
  ∀ (k : ℕ) (r H U : ℤ), Narrow R H U → ∃ j : ℤ, (0 ≤ j ∧ j < 2) ∧
    Thin K (Hit (zoom p k r) (fun x => u (2^k*x+r)) V R j (Shell H U))

structure Tower (K : ℕ) (V R : ℤ) where
  p : Ranking
  inj : Function.Injective p
  u : ℤ → ℤ
  d : ℤ
  pos : 0 < d
  axis : ∀ a b, u (a+b) = u a+d*b
  law : Local K p u V R

namespace Tower

variable {V R : ℤ} {K : ℕ} (v : Tower K V R)

theorem base {H U : ℤ} (h : Narrow R H U) :
    ∃ j : ℤ, (0 ≤ j ∧ j < 2) ∧ Thin K (Hit v.p v.u V R j (Shell H U)) := by
  simpa [show zoom v.p 0 0 = v.p by funext x; simp [zoom]] using v.law 0 0 H U h

def down (j : ℤ) : Tower K V R where
  p := child v.p j
  inj := child_inj v.inj j
  u := fun a => v.u (2*a+j)
  d := v.d*2
  pos := mul_pos v.pos (by decide)
  axis a b := by rw [show 2*(a+b)+j=2*a+j+2*b by omega,v.axis,mul_assoc]
  law k r H U ht := by
    obtain ⟨i,hi,h⟩ := v.law (k+1) (2*r+j) H U ht
    refine ⟨i,hi,?_⟩
    have e (x : ℤ) : 2*(2^k*x+r)+j=2^(k+1)*x+(2*r+j) := by ring
    have q : zoom (child v.p j) k r = zoom v.p (k+1) (2*r+j) := by
      funext a
      unfold zoom child
      rw [e]
    simpa only [q,e] using h

theorem third (a b : ℤ) : v.u (2*b-a) = 2*v.u b-v.u a := by
  have h (x : ℤ) : v.u x=v.u 0+v.d*x := by simpa using v.axis 0 x
  rw [h (2*b-a),h a,h b]; ring

theorem unbounded (r q U : ℤ) (hq : 0 < q) :
    ∃ x : ℤ, U ≤ v.u x ∧ ∃ i : ℤ, x=r+q*i := by
  let i := max 0 (U-v.u r)
  have hi : 0 ≤ i := le_max_left _ _
  have hx := le_mul_of_one_le_left hi (show 1 ≤ q by omega)
  have hy := le_mul_of_one_le_left (mul_nonneg hq.le hi) (show 1 ≤ v.d from v.pos)
  refine ⟨r+q*i,?_,i,rfl⟩
  rw [v.axis]
  unfold i at *
  omega

theorem fence (n : ℕ) : ∃ M : ℤ, ∀ x, v.p x < n → v.u x ≤ M := by
  classical
  let S := (finite_pre v.inj n).toFinset
  let m := S.sup (fun x => (v.u x).natAbs)
  refine ⟨m,fun x hx => ?_⟩
  have hx' : x ∈ S := (finite_pre v.inj n).mem_toFinset.mpr hx
  have : (v.u x).natAbs ≤ m := Finset.le_sup (f := fun z => (v.u z).natAbs) hx'
  omega

end Tower
end Erdos195.Stack

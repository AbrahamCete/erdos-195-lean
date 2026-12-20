import Erdos195.BeaconLine

/-!
# An oriented guard only on radially separated pairs

In every lattice a bit marks the left member of an active pair.
The guard only concerns two points on a *strict common ray*, with
the farther arbitrarily many times as far from zero as the nearer.
Their reflection can be on the other ray.
-/

namespace Erdos195.Beacon

def Far (V R a b : ℤ) := (V ≤ a ∧ R*a ≤ b) ∨ (b ≤ -V ∧ a ≤ R*b)

def Safe (p : Ranking) (a b : ℤ) :=
  (p a < p b → p (2*b-a) < p b) ∧ (p b < p a → p (2*a-b) < p a)

def Faces (p : Ranking) (u : ℤ → ℤ) (V R j : ℤ) := ∀ a b,
  a%2=j → b%2≠j → Far V R (u a) (u b) → Safe p a b

def Table (p : Ranking) (u : ℤ → ℤ) (V R : ℤ) :=
  ∀ (k : ℕ) (r : ℤ), ∃ j : ℤ, (0 ≤ j ∧ j < 2) ∧
    Faces (zoom p k r) (fun x => u (2^k*x+r)) V R j

structure Seat (V R : ℤ) where
  p : Ranking
  inj : Function.Injective p
  u : ℤ → ℤ
  d : ℤ
  pos : 0 < d
  axis : ∀ a b, u (a+b) = u a+d*b
  table : Table p u V R

namespace Seat

variable {V R : ℤ} (v : Seat V R)

theorem base : ∃ j : ℤ, (0 ≤ j ∧ j < 2) ∧ Faces v.p v.u V R j := by
  simpa [show zoom v.p 0 0 = v.p by funext x; simp [zoom]] using v.table 0 0

def down (j : ℤ) : Seat V R where
  p := child v.p j
  inj := child_inj v.inj j
  u := fun a => v.u (2*a+j)
  d := v.d*2
  pos := mul_pos v.pos (by decide)
  axis a b := by rw [show 2*(a+b)+j=2*a+j+2*b by omega,v.axis,mul_assoc]
  table k r := by
    obtain ⟨i,hi,h⟩ := v.table (k+1) (2*r+j)
    refine ⟨i,hi,?_⟩
    have e (x : ℤ) : 2*(2^k*x+r)+j=2^(k+1)*x+(2*r+j) := by ring
    have q : zoom (child v.p j) k r = zoom v.p (k+1) (2*r+j) := by
      funext a
      unfold zoom child
      rw [e]
    simpa only [q,e] using h

/-- Reversing the physical axis complements the chosen bit. -/
def flip : Seat V R where
  p := rev v.p
  inj := rev_inj v.inj
  u := fun a => -v.u (-a)
  d := v.d
  pos := v.pos
  axis a b := by rw [neg_add, v.axis,mul_neg]; omega
  table k r := by
    obtain ⟨i,hi,h⟩ := v.table k (-r)
    refine ⟨1-i,⟨by omega,by omega⟩,?_⟩
    intro a b ha hb hf
    have e (x : ℤ) : 2^k*(-x)+ -r= -(2^k*x+r) := by ring
    have he := h (-b) (-a) (by omega) (by omega)
    simp only [e] at he
    dsimp only at hf
    have ht : Far V R (v.u (-(2^k*b+r))) (v.u (-(2^k*a+r))) := by
      rcases hf with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [mul_neg] at h₂
      · exact .inr ⟨by omega,by omega⟩
      · exact .inl ⟨by omega,by omega⟩
    specialize he ht
    unfold Safe zoom at he
    rw [show 2*(-a)- -b = -(2*a-b) by omega,show 2*(-b)- -a = -(2*b-a) by omega] at he
    simp only [e] at he
    exact ⟨he.2,he.1⟩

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

end Seat
end Erdos195.Beacon

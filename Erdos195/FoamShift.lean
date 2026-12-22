import Erdos195.FoamField

/-! # Shifting the chosen offset without leaving the live mask -/

namespace Erdos195.Foam
open Erdos195.Cable Erdos195.Crane Finset

variable {s : Finset ℕ} {k D q r m L Q : ℕ} {P : ℕ → Prop} {f : ℕ → ℕ}

theorem shift (e : r%((k+1)*D)=q%((k+1)*D)) :
    ∃ h : ℤ, (r:ℤ) = q+(k+1:ℤ)*(D*h) := by
  let M := (k+1)*D
  have := Nat.mod_add_div q M
  have := Nat.mod_add_div r M
  refine ⟨↑(r/M)-↑(q/M),?_⟩
  rw [← mul_assoc,show (↑k+1:ℤ)*D = M by unfold M;push_cast;rfl,
    mul_sub,← Nat.cast_mul,← Nat.cast_mul]
  change r%M = q%M at e
  omega

theorem same {n n' : ℕ} {h : ℤ} (e : (n':ℤ) = n-D*h) : n%D = n'%D := by
  have v := congrArg (fun x : ℤ => x%(D:ℤ)) e
  rw [Int.sub_mul_emod_self_left] at v
  exact_mod_cast v.symm

def Parent (k q m n : ℕ) :=
  ∃ t : ℕ, q < t ∧ k*t = n+q ∧ n+t = m

theorem Field.choices (g : Field s k D P f) (p : 0 < k) (v : k ≤ 2)
    (u : s.sup id ≤ Q) (w : 4*(L+Q+1) ≤ m) (l : P m) :
    ∃ q ∈ s, ∀ r : ℕ, r ≤ Q → r%((k+1)*D)=q%((k+1)*D) →
      ∃ n : ℕ, L ≤ n ∧ n < m ∧ P n ∧ Parent k r m n := by
  obtain ⟨q,a,t,e,z⟩ := g.next m l
  have small := (le_sup (f := id) a).trans u
  change q ≤ Q at small
  refine ⟨q,a,fun r h b => ?_⟩
  obtain ⟨d,c⟩ := shift b
  let i := ((k:ℤ)*t-q).toNat
  let j := t+D*d
  let n := ((k:ℤ)*j-r).toNat
  have e' : (m:ℤ) = (k+1:ℤ)*j-r := by unfold j;rw [e,c];ring
  have x : (i:ℤ) = k*t-q := by unfold i;interval_cases k <;> omega
  have y : (n:ℤ) = k*j-r := by unfold n;interval_cases k <;> omega
  have eq : i%D=n%D := same (h := d) (by rw [x,y,c];unfold j;ring)
  refine ⟨n,?_,?_,g.period i n (z i x) eq,j.toNat,?_,?_,?_⟩ <;>
    interval_cases k <;> omega

end Erdos195.Foam

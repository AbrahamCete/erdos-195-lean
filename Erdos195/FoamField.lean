import Erdos195.CraneFront

/-! # A periodic supply of inverse choices -/

namespace Erdos195.Foam
open Erdos195.Cable Erdos195.Crane Finset

/-- A syndetic mask with at least one approved predecessor per live site.
The arithmetic condition on integers is independent of boundary effects. -/
structure Field (s : Finset ℕ) (k D : ℕ) (P : ℕ → Prop) (f : ℕ → ℕ) : Prop where
  proj : Project P D f
  period : ∀ m n : ℕ, P m → m%D=n%D → P n
  next : ∀ m, P m → ∃ q ∈ s, ∃ t : ℤ,
    m = (k+1:ℤ)*t-q ∧ ∀ n : ℕ, (n:ℤ) = k*t-q → P n

variable {s : Finset ℕ} {k j D : ℕ}

theorem complete (h : Basis k s) : Field s k 1 (fun _ => True) id where
  proj := ⟨fun _ => le_rfl,fun _ => Nat.lt_succ_self _,fun _ _ => trivial,fun _ _ => rfl⟩
  period := fun _ _ _ _ => trivial
  next := by
    intro m _
    obtain ⟨q,g,t,e⟩ := h m
    refine ⟨q,g,t,?_,fun _ _ => trivial⟩
    have := congrArg (Nat.cast : ℕ → ℤ) e
    push_cast at this
    omega

theorem delayed (a : Start s) (b : Split s (j+1)) :
    ∃ f, Field s 2 (3^(j+1)) (fun m => Live s (j+1) m) f := by
  obtain ⟨f,g⟩ := retraction a (j+1)
  refine ⟨f,g,?_,?_⟩
  · intro m n e eq
    let d := (3:ℕ)^(j+1)
    convert e.shift (↑(n/d)-↑(m/d)) using 1
    have := Nat.mod_add_div n d
    have := Nat.mod_add_div m d
    rw [mul_sub,show (3:ℤ)^(j+1)=↑d by unfold d;norm_cast,← Nat.cast_mul,← Nat.cast_mul]
    change m%d=n%d at eq
    omega
  intro m v
  obtain ⟨q,h,t,r,w⟩ := v.back a b
  refine ⟨q,h,t,by norm_num;exact r,fun n z => ?_⟩
  rw [z];norm_num;exact w

end Erdos195.Foam

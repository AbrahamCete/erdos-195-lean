import Erdos195.CoveLane
import Erdos195.Binary

/-! # Simultaneous interpolation at all cuts not crossed by a triple -/

namespace Erdos195.Cove
open Erdos195.Gale Finset

/-- The order on this pair is certified by some cut with no
straddling triple in the padded interval. -/
def Apart (p : Ranking) (l r x y : ℤ) :=
  ∃ T : ℕ, Field p T l r ∧ p x < T ∧ T ≤ p y

private def Ask (p : Ranking) (l r a b s d i : ℤ) :=
  ∃ x y : ℤ, Inside a b (s+x*d) ∧ Inside a b (s+y*d) ∧
    x%2 ≠ y%2 ∧ Apart p l r (s+x*d) (s+y*d) ∧ x%2=i

variable {p : Ranking} {l r a b s d x y : ℤ}

private theorem agree (c : Core l r a b) (hd : 0 < d) {i j : ℤ}
    (f : Ask p l r a b s d i) (g : Ask p l r a b s d j) : i=j := by
  obtain ⟨x,y,hx,hy,ox,⟨T,w,ex,ey⟩,rfl⟩ := f
  obtain ⟨u,v,hu,hv,ou,⟨U,q,eu,ev⟩,rfl⟩ := g
  exact lane w q c hd hx hy hu hv ox ou ex ey eu ev

/-- All cuts in the outer interval without a straddler are
respected in the core by one and the same triple-free order.
No restriction is imposed within the resulting time blocks. -/
theorem interpolate (p : Ranking) (c : Core l r a b) :
    ∃ e : Preference, ∀ {x y : ℤ}, Inside a b x → Inside a b y →
      Apart p l r x y → code e x < code e y := by
  classical
  let e : Preference := fun k s => if Ask p l r a b s (2^k) 0 then 0 else 1
  refine ⟨e,?_⟩
  intro x y hx hy g
  have hn : x ≠ y := by
    rintro rfl
    obtain ⟨T,_,_,_⟩ := g
    omega
  obtain ⟨k,s,u,v,h₀,h₁,o,rfl,rfl⟩ := first_split x y hn
  rw [code_split e k s o,bit_canonical e k h₀ h₁]
  have h : Ask p l r a b s (2^k) (u%2) := by
    rw [add_comm _ s,mul_comm _ u] at hx
    rw [add_comm _ s,mul_comm _ v] at hy
    rw [add_comm _ s,mul_comm _ u,add_comm _ s,mul_comm _ v] at g
    exact ⟨u,v,hx,hy,o,g,rfl⟩
  unfold e
  split
  next t => have := agree c (by positivity) h t;omega
  next t =>
    have : u%2 ≠ 0 := by intro hf;rw [hf] at h;exact t h
    omega

end Erdos195.Cove

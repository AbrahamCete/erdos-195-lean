import Erdos195.FoamCrown

/-! # Putting both directions and both run shapes on one progression -/

namespace Erdos195.Foam
open Erdos195.Cable Erdos195.Crane Finset

open Erdos195.RayMerge Erdos195.Bow

variable {p : Ranking} {x z d : ℤ} {k g y : ℕ}

variable {M N : ℕ} {a b : ℤ}

def Double (p : Ranking) (x d : ℤ) (k g : ℕ) :=
  Flush p x d k g ∧ Flush p x (-d) k g

theorem Paired.expand (v : Paired p x d k g) (b : ℕ) : Paired p x d k (g*b) :=
  ⟨v.1.expand b,v.2.expand b⟩

theorem lanes (e : M=(k+1)*g) (a : ℤ)
    (v : ∀ i : ℤ, Paired p (z+d*(a+M*i)) d k g) (n : ℤ) :
    Double p (z+d*(a+M*n)) d k g := by
  subst M
  constructor
  · apply flush
    intro i
    convert (v (n+i)).1 using 1
    push_cast;ring
  apply flush
  intro i
  convert (v (n-i)).2 using 1
  push_cast;ring

theorem join {L R : ℤ → Prop} (u : Nat.Coprime M N)
    (l : ∀ i : ℤ, L (a+M*i)) (r : ∀ i : ℤ, R (b+N*i)) :
    ∃ c : ℤ, ∀ i : ℤ, L (c+↑(M*N : ℕ)*i) ∧ R (c+↑(M*N : ℕ)*i) := by
  have v := Nat.gcd_eq_gcd_ab M N
  rw [u.gcd_eq_one,Nat.cast_one] at v
  refine ⟨a+M*((b-a)*M.gcdA N),fun i => ?_⟩
  rw [Nat.cast_mul]
  constructor
  · convert l ((b-a)*M.gcdA N+N*i) using 1;ring
  convert r ((a-b)*M.gcdB N+M*i) using 1
  linear_combination (a-b)*v

/-- All four two-sided runs, separately for every length.
The four heavy sets of base steps need not intersect. -/
def Quad (p : Ranking) (x d : ℤ) (g h : ℕ) :=
  Double p x d 1 g ∧ Double p x d 2 h

theorem Quad.full {h : ℕ} (v : Quad p x d g h) : Full p x d :=
  ⟨⟨v.1.1.word,v.2.1.word⟩,⟨v.1.2.word,v.2.2.word⟩⟩

end Erdos195.Foam

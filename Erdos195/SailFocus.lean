import Erdos195.SailUniform
import Erdos195.SurfFocus
import Erdos195.SurgeBurst

/-! # Localizing a single alternative over all choices of test -/

namespace Erdos195.Sail
open Surf Erdos195.Span Finset

/-- An explicit price with h iterated logarithms and the tariff
D·⌊2^i/(i+1)²⌋. -/
noncomputable def standard (h D N : ℕ) : Test where
  B m := price h m
  pos i := by exact_mod_cast price_pos h i
  sum := price_sum h
  a := Surge.tariff D
  cheap := Surge.cheap_tariff D
  N := N

variable {p : Ranking} {s : Kind} {ε : ℝ}

theorem Uniform.focus (w : Uniform p s) (he : 0 < ε) (I : ℕ) :
    ∃ k ≥ I, ∃ r ∈ row (2^k), ∀ (t : Test) (J : ℕ),
      1-ε < ((trace (prize p t s) J).part k r).size := by
  classical
  let S := fun u : Test × ℕ => trace (prize p u.1 s) u.2
  have : Nonempty Test := ⟨standard 0 0 0⟩
  have ht (F : Finset (Test × ℕ)) :
      ∃ v, ∀ u ∈ F, ∀ k r, ((S v).part k r).size ≤ ((S u).part k r).size := by
    obtain ⟨t,ht⟩ := Test.directed Prod.fst F (standard 0 0 0)
    refine ⟨(t,F.sup Prod.snd),?_⟩
    intro u hu k r
    apply Stop.size_mono
    intro n
    apply frac_mono
    rintro x _ ⟨j,h₁,h₂,y,hy,hd⟩
    exact ⟨j,(le_sup (f := Prod.snd) hu).trans h₁,h₂,y,(ht u hu).weaken hy,hd⟩
  obtain ⟨k,hk,r,hr,h⟩ := concentrate (S := S) (R := 4) (by norm_num)
    (fun u => w _ _) ht he I
  exact ⟨k,hk,r,hr,fun t J => h (t,J)⟩

end Erdos195.Sail

import Erdos195.SurfBend

/-! # One of eight classes is missing from any profitable move -/

namespace Erdos195.Surf
open Erdos195.Span Rill

structure Gate (R : RelationZ) (m : ℤ) : Prop where
  top : Panel 2 R (8*m)
  split : ∀ r : ℤ, Bit r → Fork (Rill.Sub R r 2) (4*m)

variable {R : RelationZ} {m r x : ℤ} {A : ℤ → Prop}

def AllEight (A : ℤ → Prop) := ∀ j ∈ row 8, ∃ x, A x ∧ x%8=j

private theorem early (v : Gate R m) (g : Gain R (8*m) A) (h : AllEight A)
    (hx : A x) (hi : R x (x+1)) : False := by
  let r := 1-x%2
  have hr : Bit r := by unfold Bit r;omega
  apply (v.split r hr).hole
  intro j hj hu
  obtain ⟨y,hy,he⟩ := h (2*j+r) (mem_row.mpr (by unfold r;omega))
  have hs := g.stay hy
  have ht := g.stay hx
  have hp : x%2 ≠ (8*m+y)%2 := by unfold r at he;omega
  let z := 8*m+y
  have no (i : ℕ) (hl : i < 2) : ¬R (z-2^(i+1)) z := fun a =>
    g.block hx hy (v.top.enter ht.1 ht.2 (by omega) (by omega) hp i hl hi a)
  have heq : r+2*(z/2)=z := by unfold z r at *;omega
  refine ⟨z/2,by unfold z;omega,by unfold z;omega,by unfold z r at *;omega,?_,?_⟩
  · unfold Nimble Rill.Sub
    rw [show r+2*(z/2-1)=z-2^(0+1:ℕ) by omega,heq]
    exact no 0 (by decide)
  unfold Rill.Sub
  rw [show r+2*(z/2-2)=z-2^(1+1:ℕ) by omega,heq]
  exact no 1 (by decide)

private theorem late (v : Gate R m) (g : Gain R (8*m) A) (h : AllEight A)
    (hx : A x) (hi : R (8*m+x-1) (8*m+x)) : False := by
  let r := 1-x%2
  have hr : Bit r := by unfold Bit r;omega
  apply (v.split r hr).rev.hole
  intro j hj hu
  obtain ⟨y,hy,he⟩ := h (2*(3-j)+r) (mem_row.mpr (by unfold r;omega))
  have hs := g.stay hy
  have ht := g.stay hx
  have hp : y%2 ≠ (8*m+x)%2 := by unfold r at he;omega
  have no (i : ℕ) (hl : i < 2) : ¬R y (y+2^(i+1)) := fun a =>
    g.block hy hx (v.top.exit hs.1 hs.2 (by omega) (by omega) hp i hl a hi)
  let z := 2*(4*m)-1-y/2
  have heq : r+2*(2*(4*m)-1-z)=y := by unfold z r at *;omega
  refine ⟨z,by unfold z;omega,by unfold z;omega,by unfold z r at *;omega,?_,?_⟩
  · unfold Nimble Rev Rill.Sub
    rw [heq,show r+2*(2*(4*m)-1-(z-1))=y+2^(0+1:ℕ) by omega]
    exact no 0 (by decide)
  unfold Rev Rill.Sub
  rw [heq,show r+2*(2*(4*m)-1-(z-2))=y+2^(1+1:ℕ) by omega]
  exact no 1 (by decide)

theorem Gate.miss (v : Gate R m) (g : Gain R (8*m) A) :
    ∃ r ∈ row 8, ∀ x, A x → x%8 ≠ r := by
  by_contra! h
  have u : AllEight A := h
  obtain ⟨x,hx,he⟩ := u 0 (mem_row.mpr (by decide))
  obtain ⟨y,hy,hg⟩ := u 1 (mem_row.mpr (by decide))
  rcases g.trigger v.top.rules ⟨x,hx,by omega⟩ ⟨y,hy,by omega⟩ with
    ⟨_,ha,hb⟩|⟨_,ha,hb⟩
  · exact early v g u ha hb
  exact late v g u ha hb

end Erdos195.Surf

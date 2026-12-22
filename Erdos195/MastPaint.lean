import Erdos195.MastRays

/-! # One endpoint grid preserves all frame colours simultaneously -/

namespace Erdos195.Mast
open Erdos195.Keel

variable {κ : Type} {K N k D Z : ℕ}

/-- The whole product for *each* frame independently has the central colour. -/
def Stencil (K N k d z δ : ℕ) (C : ℕ → ℕ → κ) :=
  ∀ {a h}, Frame K N a h → ∀ i j : ℕ, i < k → j < k →
    let x := first a d z
    let y := other a h d z
    d ≤ x+δ*i ∧ K*(x+δ*i+1) ≤ y+δ*j ∧ C (x+δ*i) (y+δ*j) = C x y

theorem paint (K N k : ℕ) (κ : Type) [Finite κ] :
    ∃ W : ℕ, 0 < W ∧ ∀ (C : ℕ → ℕ → κ) (D Z : ℕ), Z+W ≤ D →
      ∃ d z δ : ℕ, D ≤ d ∧ d < D+W ∧ Z ≤ z ∧ z < Z+W ∧ 0 < δ ∧ δ ≤ W ∧
        Stencil K N k d z δ C := by
  classical
  obtain ⟨L,hl,v⟩ := square (side N k) (Fin (N+1) → Fin (N+1) → κ)
  refine ⟨L+L*N.factorial,by omega,?_⟩
  intro C D Z h
  let F (i j : ℕ) (a b : Fin (N+1)) :=
    C (first a (D+i) (Z+j)) (other a b (D+i) (Z+j))
  obtain ⟨x,y,e,t,he,hu,fit⟩ := v F
  have h₀ : 0 < side N k := by unfold side;omega
  obtain ⟨l,r,mid⟩ := fit 0 _ h₀ (middle N k)
  rw [mul_zero,add_zero] at l mid
  have hv : center N k e (Z+y) < Z+L := by unfold center;omega
  have ht := Nat.mul_le_mul_right N.factorial hu
  refine ⟨D+x,center N k e (Z+y),e*N.factorial,by omega,by omega,?_,by omega,
    Nat.mul_pos he (Nat.factorial_pos _),by omega,?_⟩
  · unfold center;omega
  intro a b f i j hi hj
  obtain ⟨u,w,pu,pw,sx,sy⟩ := f.pull (show center N k e (Z+y) < D+x by omega) hi hj
  dsimp only
  rw [←sx,←sy]
  obtain ⟨_,bw,g⟩ := fit u w pu pw
  have sc := f.bounds (show Z+y+e*w < D+x+e*u by omega)
  refine ⟨(Nat.le_add_right ..).trans sc.1,sc.2.1,?_⟩
  have := f.2.2
  have cmp := congrFun (congrFun (g.trans mid.symm)
    (⟨a,by omega⟩ : Fin (N+1))) (⟨b,by omega⟩ : Fin (N+1))
  simpa only [F,center,add_assoc] using cmp

end Erdos195.Mast

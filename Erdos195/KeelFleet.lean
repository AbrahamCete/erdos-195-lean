import Erdos195.KeelColour

/-! # Synchronized crossing rectangles in every sufficiently large box -/

namespace Erdos195.Keel

open Erdos195.RayMerge

variable {ι κ : Type} {K N k D Z : ℕ}
  {A : ι → Ray} {s : ι → Bool} {C : ι → ℕ → ℕ → κ}

private theorem assemble {d z e : ℕ} (h : center N k e z < d)
    (front : ∀ y, y < side N k → z+e*y < d)
    (u : ι → Token N κ)
    (v : ∀ x y, x < side N k → y < side N k →
      ∀ i, Fits K (A i) (s i) (C i) (d+e*x) (z+e*y) (u i)) :
    Fleet K N k A s C d (center N k e z) (e*N.factorial) := by
  intro i
  have hh : 0 < side N k := by unfold side;omega
  have f := (v 0 0 hh hh i).1
  refine ⟨_,_,(u i).2.2.1,(u i).2.2.2,f,?_⟩
  intro a b ha hb
  obtain ⟨x,y,hx,hy,ea,eb⟩ := f.pull h ha hb
  dsimp only
  rw [←ea,←eb]
  have g := f.lane (show z+e*y < d+e*x by have := front y hy;omega)
  exact ⟨le_trans (Nat.le_add_right ..) g.start,g.wide,(v x y hx hy i).2⟩

def Boards (K N k W : ℕ) (ι κ : Type) :=
  ∀ (A : ι → Ray) (s : ι → Bool) (C : ι → ℕ → ℕ → κ),
    (∀ i, Function.Injective (A i)) → (∀ i, RayMerge.Clean (A i)) →
    ∀ D Z : ℕ, Z+W ≤ D →
    ∃ d z δ : ℕ, D ≤ d ∧ d < D+W ∧ Z ≤ z ∧ z < Z+W ∧
      0 < δ ∧ δ ≤ W ∧ Fleet K N k A s C d z δ

theorem covers.fleet (f : covers K N) (k : ℕ) (ι κ : Type) [Finite ι] [Finite κ] :
    ∃ W : ℕ, 0 < W ∧ Boards K N k W ι κ := by
  classical
  obtain ⟨L,hl,v⟩ := square (side N k) (ι → Token N κ)
  refine ⟨L+L*N.factorial,by omega,?_⟩
  intro A s C ha ca D Z h
  have test (x y : ℕ) (i : ι) : ∃ u : Token N κ, y < L →
      Fits K (A i) (s i) (C i) (D+x) (Z+y) u := by
    by_cases q : y < L
    · obtain ⟨u,hu⟩ := f.fits (ha i) (ca i) (s i) (C i) (show Z+y < D+x by omega)
      exact ⟨u,fun _ => hu⟩
    obtain ⟨u,_⟩ := f.fits (ha i) (ca i) (s i) (C i) (show Z < D by omega)
    exact ⟨u,fun hy => False.elim (q hy)⟩
  choose b hb using test
  obtain ⟨x,y,e,t,he,hu,fit⟩ := v b
  have h₀ : 0 < side N k := by unfold side;omega
  obtain ⟨l,r,_⟩ := fit 0 _ h₀ (middle N k)
  rw [mul_zero,add_zero] at l
  have hv : center N k e (Z+y) < Z+L := by unfold center;omega
  have ht := Nat.mul_le_mul_right N.factorial hu
  refine ⟨D+x,center N k e (Z+y),e*N.factorial,by omega,by omega,?_,by omega,
    Nat.mul_pos he (Nat.factorial_pos _),by omega,assemble (by omega) ?_ t ?_⟩
  · unfold center;omega
  · intro j hj
    have := (fit 0 j h₀ hj).2.1
    omega
  intro a c ha' hc' i
  obtain ⟨_,hy,eq⟩ := fit a c ha' hc'
  rw [←eq,add_assoc,add_assoc]
  exact hb _ _ i hy

theorem keel (K k : ℕ) (ι κ : Type) [Finite ι] [Finite κ] :
    ∃ N W : ℕ, 0 < N ∧ 0 < W ∧ covers K N ∧ Boards K N k W ι κ := by
  obtain ⟨N,hn,f⟩ := finite K
  obtain ⟨W,hw,g⟩ := f.fleet k ι κ
  exact ⟨N,W,hn,hw,f,g⟩

end Erdos195.Keel

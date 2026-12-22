import Erdos195.MastTile

/-! # Synchronized two-sided angular tests for arbitrary clean rays -/

namespace Erdos195.Mast
open Erdos195.Keel

open Erdos195.RayMerge

variable {ι κ : Type} {K N k d z δ : ℕ}

theorem Stencil.map {β : Type} {C : ℕ → ℕ → κ}
    (p : Stencil K N k d z δ C) (f : κ → β) :
    Stencil K N k d z δ (fun x y => f (C x y)) := by
  intro a h g i j hi hj
  obtain ⟨l,r,e⟩ := p g i j hi hj
  exact ⟨l,r,congrArg f e⟩

theorem fleet (K k : ℕ) (ι κ : Type) [Finite ι] [Finite κ] :
    ∃ N W : ℕ, 0 < N ∧ 0 < W ∧ Rich K N ∧
      ∀ (A B : ι → Ray) (C : ι → ℕ → ℕ → κ),
        (∀ i, Function.Injective (A i)) → (∀ i, RayMerge.Clean (A i)) →
        (∀ i, Function.Injective (B i)) → (∀ i, RayMerge.Clean (B i)) →
        ∀ D Z : ℕ, Z+W ≤ D →
        ∃ d z δ : ℕ, D ≤ d ∧ d < D+W ∧ Z ≤ z ∧ z < Z+W ∧ 0 < δ ∧ δ ≤ W ∧
          ∀ i, Bank K N k d z δ (A i) (B i) (C i) := by
  obtain ⟨N,hn,f⟩ := rich K
  obtain ⟨W,hw,g⟩ := paint K N k (ι → Stamp × κ)
  refine ⟨N,W,hn,hw,f,?_⟩
  intro A B C ha ca hb cb D Z h
  obtain ⟨d,z,δ,l,r,u,v,s,t,p⟩ := g (fun x y i => (word (A i) (B i) x y,C i x y)) D Z h
  exact ⟨d,z,δ,l,r,u,v,s,t,fun i =>
    bank f (ha i) (ca i) (hb i) (cb i) (by omega) (p.map (fun b => b i))⟩

/-- All sixteen requests have the same box, centre, mesh and microstep.
They need not have the same frame or the same word. -/
theorem pair (K k : ℕ) (κ : Type) [Finite κ] :
    ∃ N W : ℕ, 0 < N ∧ 0 < W ∧ ∀ {A B : Ray},
      Function.Injective A → RayMerge.Clean A → Function.Injective B → RayMerge.Clean B →
      ∀ (C E : ℕ → ℕ → κ) (D Z : ℕ), Z+W ≤ D →
      ∃ d z δ : ℕ, D ≤ d ∧ d < D+W ∧ Z ≤ z ∧ z < Z+W ∧ 0 < δ ∧ δ ≤ W ∧
        Bank K N k d z δ A B C ∧ Bank K N k d z δ B A E := by
  obtain ⟨N,W,hn,hw,_,g⟩ := fleet K k Bool κ
  refine ⟨N,W,hn,hw,?_⟩
  intro A B ha ca hb cb C E D Z h
  let F (i : Bool) := if i then A else B
  obtain ⟨d,z,e,l,r,u,v,s,t,p⟩ := g F (fun i => F (!i)) (fun i => if i then C else E)
    (by intro i;unfold F;split <;> assumption) (by intro i;unfold F;split <;> assumption)
    (by intro i;unfold F;split <;> assumption) (by intro i;unfold F;split <;> assumption) D Z h
  exact ⟨d,z,e,l,r,u,v,s,t,p true,p false⟩

end Erdos195.Mast

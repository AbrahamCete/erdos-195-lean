import Erdos195.KeelFleet

/-! # Cartesian alternatives for arbitrary clean rays -/

namespace Erdos195.Keel

open Erdos195.RayMerge

variable {ι κ : Type} {A B : Ray} {K N k d z δ x y : ℕ} {s t : Bool}
    {C : ℕ → ℕ → κ} {c : κ}

theorem Trace.arrow (v : Trace A s s C c x y) (B : Ray) : Arrow A B s x y :=
  v.last.arrow v.first

theorem Trace.lock (v : Trace A s t C c x y) (g : NoCross A B)
    (w : Across A B (!s) x y) : t = !s := by
  by_contra ht
  have eq : t = s := by cases s <;> cases t <;> simp_all
  subst t
  have q := v.arrow B
  cases s <;> simp only [Across,Arrow,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,↓reduceIte] at w q
  · exact noCross_iff.mp g _ _ w q.demand
  exact noCross_iff.mp g _ _ q.demand w

/-- Each column is a different opposite endpoint. A *single* reverse
implication anywhere in this product forces every row and column of it
to use the turning rather than the monotone alternative. -/
def Product (K N k d z δ : ℕ) (A B : Ray) (s : Bool) (C : ℕ → ℕ → κ) :=
  ∃ a h : ℕ, ∃ t : Bool, ∃ c : κ, Frame K N a h ∧
    ∀ i j : ℕ, i < k → j < k →
      let x := first a d z+δ*i
      let y := other a h d z+δ*j
      d ≤ x ∧ K*(x+1) ≤ y ∧ Trace A s t C c x y ∧
      (t=s → Arrow A B s x y) ∧ (NoCross A B → Across A B (!s) x y → t=(!s))

theorem Fleet.product {F : ι → Ray} {S : ι → Bool} {P : ι → ℕ → ℕ → κ}
    (f : Fleet K N k F S P d z δ) (i : ι) (B : Ray) :
    Product K N k d z δ (F i) B (S i) (P i) := by
  obtain ⟨a,h,t,c,v,r⟩ := f i
  refine ⟨a,h,t,c,v,fun u w hu hw => ?_⟩
  obtain ⟨l,m,g⟩ := r u w hu hw
  refine ⟨l,m,g,?_,g.lock⟩
  rintro rfl
  exact g.arrow B

/-- Both directions on each side, with a common bounded microstep.
The four products need not use the same pair of macro-coefficients. -/
theorem pair (K k : ℕ) (κ : Type) [Finite κ] :
    ∃ N W : ℕ, 0 < N ∧ 0 < W ∧ ∀ {A B : Ray},
      Function.Injective A → RayMerge.Clean A → Function.Injective B → RayMerge.Clean B →
      ∀ (C : Bool → Bool → ℕ → ℕ → κ) (D Z : ℕ), Z+W ≤ D →
      ∃ d z δ : ℕ, D ≤ d ∧ d < D+W ∧ Z ≤ z ∧ z < Z+W ∧ 0 < δ ∧ δ ≤ W ∧
      ∀ s, Product K N k d z δ A B s (C true s) ∧ Product K N k d z δ B A s (C false s) := by
  obtain ⟨N,W,hn,hw,_,g⟩ := keel K k (Bool × Bool) κ
  refine ⟨N,W,hn,hw,?_⟩
  intro A B ha ca hb cb C D Z h
  let F := fun i : Bool × Bool => if i.1 then A else B
  obtain ⟨d,z,δ,u,v,x,y,a,b,f⟩ := g F Prod.snd (fun i => C i.1 i.2)
    (by intro i;unfold F;split <;> assumption)
    (by intro i;unfold F;split <;> assumption) D Z h
  exact ⟨d,z,δ,u,v,x,y,a,b,fun s => ⟨f.product (true,s) B,f.product (false,s) A⟩⟩

end Erdos195.Keel

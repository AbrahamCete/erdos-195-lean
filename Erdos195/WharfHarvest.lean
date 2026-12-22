import Erdos195.WharfBoard

/-! # Arbitrary specified rows have a common full set of columns -/

namespace Erdos195.Wharf
open Finset Erdos195.RayMerge

variable {A B : Ray} {s t X Y U V H : Finset ℕ} {R : ℕ → ℕ → Prop}
    {r k n m l x y : ℕ} {b : Bool}

def Event (A B : Ray) (R : ℕ → ℕ → Prop) (s t U V H : Finset ℕ)
    (r : ℕ) (b : Bool) (x y : ℕ) :=
  x ∈ s ∧ y ∈ t ∧ Oriented R b x y ∧
  Fresh s t U V H r x y ∧ Verdict A B b x y

theorem Board.except (w : Board A B R s t U V H r k n l X Y b) :
    ∃ E : ℕ → Finset ℕ, ∀ x ∈ X, #(E x) ≤ l ∧
      ∀ y ∈ Y, y ∉ E x → Event A B R s t U V H r b x y := by
  choose! E h using w.pay
  exact ⟨E,fun x a => ⟨(h x a).1,fun y c d =>
    ⟨w.rows a,w.cols c,w.orient x a y c,(h x a).2 y c d⟩⟩⟩

theorem Board.crop (w : Board A B R s t U V H r k n l X Y b)
    {I : Finset ℕ} (a : I ⊆ X) :
    ∃ J ⊆ Y, n ≤ #J+#I*l ∧
      ∀ x ∈ I, ∀ y ∈ J, Event A B R s t U V H r b x y := by
  obtain ⟨E,h⟩ := w.except
  have c := card_biUnion_le_card_mul I E l (fun x z => (h x (a z)).1)
  refine ⟨Y \ I.biUnion E,sdiff_subset,?_,?_⟩
  · rw [← w.width]
    exact (card_le_card_sdiff_add_card (s:=Y) (t:=I.biUnion E)).trans (by omega)
  intro x i y j
  obtain ⟨f,g⟩ := mem_sdiff.mp j
  exact (h x (a i)).2 y f (fun d => g (mem_biUnion.mpr ⟨x,i,d⟩))

theorem Board.area (w : Board A B R s t U V H r k n l X Y b) :
    ∃ W : Finset (ℕ × ℕ), W ⊆ X ×ˢ Y ∧ k*(n-l) ≤ #W ∧
      ∀ a ∈ W, Event A B R s t U V H r b a.1 a.2 := by
  obtain ⟨E,h⟩ := w.except
  let F (i : ℕ) := ({i} : Finset ℕ) ×ˢ E i
  have c := card_biUnion_le_card_mul X F l (fun i a => by simpa [F] using (h i a).1)
  refine ⟨X ×ˢ Y \ X.biUnion F,sdiff_subset,?_,?_⟩
  · have u := card_le_card_sdiff_add_card (s:=X ×ˢ Y) (t:=X.biUnion F)
    rw [card_product,w.height,w.width] at u
    rw [w.height] at c
    rw [Nat.mul_sub]
    omega
  rintro ⟨x,y⟩ z
  obtain ⟨o,f⟩ := mem_sdiff.mp z
  obtain ⟨i,j⟩ := mem_product.mp o
  exact (h x i).2 y j (fun d => f (mem_biUnion.mpr ⟨x,i,mem_product.mpr ⟨mem_singleton_self _,d⟩⟩))

/-- The selected arm is the same on the whole board, so different
surviving cells really give different radial comparisons. -/
def endpoints (b : Bool) (a : ℕ × ℕ) :=
  if b then (site a.2 a.1 0,site a.2 a.1 1) else (site a.1 a.2 0,site a.1 a.2 1)

theorem endpoints_inj (b : Bool) : Function.Injective (endpoints b) := by
  cases b
  · exact edge_inj
  intro i j h
  have q : Prod.swap i = Prod.swap j := edge_inj h
  exact Prod.swap_injective q

end Erdos195.Wharf

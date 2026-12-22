import Erdos195.WharfQuote

/-! # Arbitrary block patterns with all steps and future sites distinct -/

namespace Erdos195.Wharf
open Finset Erdos195.RayMerge

variable {A B : Ray} {s t X Y U V H : Finset ℕ} {R : ℕ → ℕ → Prop}
    {r k n m l x y : ℕ} {b : Bool}

variable {I : ℕ → Finset ℕ} {J : Finset ℕ} {f : ℕ → ℕ} {j q : ℕ}

/-- The assigned columns are distinct, but each row may be prescribed
in any number of blocks. Every future site on either ray is private,
even between different blocks, as is every individual step. -/
theorem Board.family (w : Board A B R s t U V H r k n l X Y b)
    (e : ∀ i ∈ J, I i ⊆ X) (u : ∀ i ∈ J, #(I i) ≤ q)
    (a : q*l+fee q r #J ≤ n) :
    ∃ f : ℕ → ℕ, Set.InjOn f (J : Set ℕ) ∧ Private I r J f ∧
      ∀ i ∈ J, f i ∈ Y ∧ ∀ x ∈ I i, Event A B R s t U V H r b x (f i) := by
  induction J using Finset.induction_on with
  | empty => exact ⟨id, Function.injective_id.injOn,by simp [Private],by simp⟩
  | @insert j J d ih =>
    rw [card_insert_of_notMem d] at a
    have e' : ∀ i ∈ J, I i ⊆ X := fun i h => e i (mem_insert_of_mem h)
    have u' : ∀ i ∈ J, #(I i) ≤ q := fun i h => u i (mem_insert_of_mem h)
    have a' : q*l+fee q r #J ≤ n := by
      unfold fee at a ⊢
      rw [add_mul] at a
      omega
    obtain ⟨f,s,p,g⟩ := ih e' u' a'
    obtain ⟨y,h,v,m⟩ := w.extend (e j (mem_insert_self _ _)) u' (u j (mem_insert_self _ _)) a f
    obtain ⟨o,k⟩ := v.build d s p
    refine ⟨_,o,k,?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|b
    · simp only [next,↓reduceIte]
      exact ⟨h,m⟩
    have t : i ≠ j := by rintro rfl; contradiction
    simpa only [next,t,↓reduceIte] using g i b

theorem Board.rectangle (w : Board A B R s t U V H r k n l X Y b)
    (a : k*l+fee k r m ≤ n) :
    ∃ f : ℕ → ℕ, Set.InjOn f (range m : Set ℕ) ∧ Private (fun _ => X) r (range m) f ∧
      ∀ i < m, f i ∈ Y ∧ ∀ x ∈ X, Event A B R s t U V H r b x (f i) := by
  obtain ⟨f,h,c,d⟩ := w.family (J:=range m) (I:=fun _ => X) (fun _ _ => Subset.rfl)
    (fun _ _ => w.height.le) (by rwa [card_range])
  exact ⟨f,h,c,fun i z => d i (mem_range.mpr z)⟩

theorem Board.matching (w : Board A B R s t U V H r k n l X Y b)
    (a : l+fee 1 r k ≤ n) :
    ∃ f : ℕ → ℕ, Set.InjOn f (X : Set ℕ) ∧ Private (fun x => {x}) r X f ∧
      ∀ x ∈ X, f x ∈ Y ∧ Event A B R s t U V H r b x (f x) := by
  obtain ⟨f,h,c,d⟩ := w.family (J:=X) (I:=fun x => {x}) (q:=1) (fun _ z => singleton_subset_iff.mpr z)
    (fun _ _ => by simp) (by rwa [w.height,one_mul])
  exact ⟨f,h,c,fun x z => ⟨(d x z).1,(d x z).2 x (mem_singleton_self _)⟩⟩

end Erdos195.Wharf

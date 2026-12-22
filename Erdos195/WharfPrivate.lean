import Erdos195.WharfFamily

/-! # Reading off disjointness without the auxiliary slot representation -/

namespace Erdos195.Wharf
open Finset Erdos195.RayMerge

variable {A B : Ray} {s t X Y U V H : Finset ℕ} {R : ℕ → ℕ → Prop}
    {r k n m l x y : ℕ} {b : Bool}

variable {I : ℕ → Finset ℕ} {J : Finset ℕ} {f : ℕ → ℕ} {j q : ℕ}

variable {i z d e : ℕ}

theorem Private.steps (h : Private I r J f)
    (u : i ∈ J) (v : j ∈ J) (a : x ∈ I i) (c : z ∈ I j)
    (g : stride x (f i) = stride z (f j)) : i = j ∧ x = z := by
  obtain ⟨k,o⟩ := h false i u (x,0) (by simp [slots,a]) j v (z,0) (by simp [slots,c])
    (by simpa [track] using g)
  exact ⟨k,congrArg Prod.fst o⟩

theorem Private.outer (h : Private I r J f)
    (u : i ∈ J) (v : j ∈ J) (a : x ∈ I i) (c : z ∈ I j) (d0 : d < r) (e0 : e < r)
    (g : site x (f i) d = site z (f j) e) : i = j ∧ x = z ∧ d = e := by
  obtain ⟨k,o⟩ := h false i u (x,d+1) (by simp [slots,a,d0]) j v (z,e+1) (by simp [slots,c,e0])
    (by simpa [track] using g)
  exact ⟨k,by simpa using o⟩

theorem Private.inner (h : Private I r J f)
    (u : i ∈ J) (v : j ∈ J) (a : x ∈ I i) (c : z ∈ I j) (d0 : d < r) (e0 : e < r)
    (g : site (f i) x d = site (f j) z e) : i = j ∧ x = z ∧ d = e := by
  obtain ⟨k,o⟩ := h true i u (x,d+1) (by simp [slots,a,d0]) j v (z,e+1) (by simp [slots,c,e0])
    (by simpa [track] using g)
  exact ⟨k,by simpa using o⟩

/-- Single-board versions without masks for explicit dimension bounds. -/
theorem Board.linear (w : Board A B R s t ∅ ∅ ∅ 2 k n (tax 2 (2*k) ∅ ∅ ∅) X Y b)
    (a : 29*k ≤ n) :
    ∃ f : ℕ → ℕ, Set.InjOn f (X : Set ℕ) ∧ Private (fun x => {x}) 2 X f ∧
      ∀ x ∈ X, f x ∈ Y ∧ Event A B R s t ∅ ∅ ∅ 2 b x (f x) := by
  apply w.matching
  simp only [tax,fee,card_empty]
  omega

theorem Board.square (w : Board A B R s t ∅ ∅ ∅ 2 k n (tax 2 (2*k) ∅ ∅ ∅) X Y b)
    (a : 29*k^3 ≤ n) :
    ∃ f : ℕ → ℕ, Set.InjOn f (range k : Set ℕ) ∧ Private (fun _ => X) 2 (range k) f ∧
      ∀ i < k, f i ∈ Y ∧ ∀ x ∈ X, Event A B R s t ∅ ∅ ∅ 2 b x (f i) := by
  apply w.rectangle
  refine le_trans ?_ a
  simp only [tax,fee,card_empty]
  have u : k ≤ k^2 := by exact Nat.le_self_pow (by decide : 2 ≠ 0) k
  have v : k^2 ≤ k^3 := by
    simpa [pow_succ] using Nat.mul_le_mul_right k u
  linarith

end Erdos195.Wharf

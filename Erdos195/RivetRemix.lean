import Erdos195.RivetCell
import Erdos195.RivetChains

/-!
# An opposite demand for every remix of every admissible thin clock

The pair obstruction in a terminal cell admits two alternatives:
an internal four, or a mixed four in the original stage order.
In the mixed case the actual comparison between the two signs is
irrelevant: the indicated ranges provide a rectangle of return arrows.
-/

namespace Erdos195.Rivet
open Thin Island Ray RayMerge

variable {p : Plan} {i : ℕ} {a b : ℤ} {f : ℕ ≃ ℤ}

/-- The two offsets M and N are free *independently* of the endpoints
of the cell pair. -/
theorem clamp (r : Remix p f) (hi : i%2 = 0)
    (q : Pair p i a b) (fa : Fast (p.e i) a) (fb : Fast (p.e i) b)
    (M N : ℤ) (l : p.K i ≤ M) (u : M ≤ 2*(p.K i:ℤ))
    (v : 20*(p.limit i:ℤ) ≤ N) (t : N ≤ 21*(p.limit i:ℤ)) :
    ∃ x w : ℤ, M < x ∧ x ≤ M+4 ∧ -N-5 ≤ w ∧ w < -N-1 ∧
      (Four f b a ∨ Hook f.symm b (2*b-a) x w) := by
  have fc : Fast (p.e i) (2*b-a) := by unfold Fast at fa ⊢; omega
  obtain ⟨x,w,lx,hx,lw,hw,g₁,g₂,g₃⟩ := lanes fb fc M N
  refine ⟨x,w,lx,hx,lw,hw,?_⟩
  have ho : Four f a b ∨ Four f b a := by
    simpa [orient,hi] using q.forced r
  rcases ho with h|h
  · right
    have d := p.depth i
    have s := p.limit_large i
    have z := p.bound i a
    have y := p.large i a
    have k := q.first
    have j := q.second
    have vx : p.visit i x = i :=
      p.present (Pair.ready (by omega)) ⟨by omega,by have := p.large i x; omega⟩
    have neg (c : ℤ) (lo : -(100*(p.limit i:ℤ)) ≤ c) (up : c < -(p.K i:ℤ)) :
        p.visit i c = i+1 := p.negative (Pair.ready (by omega))
          (by unfold Plan.Near; omega) (by omega)
    have vc := neg (2*b-a) (by omega) (by omega)
    have vw := neg w (by omega) (by omega)
    have vt := neg (2*w-x) (by omega) (by omega)
    have vr : p.visit i (2*x-w) = i+2 :=
      p.positive (Pair.ready (by omega)) (by unfold Plan.Near; omega)
        (by have := p.bound i (2*x-w); omega)
    have dj := p.depth (i+1)
    refine ⟨by omega,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_⟩
    · rw [show 2*b-(2*b-a) = a by omega]
      exact h.1
    · simpa [orient,hi] using r.low q.now.2 vx g₁.1 (by omega) g₁.2
    · simpa [orient,hi] using r.stages (show p.visit i x < p.visit i (2*x-w) by omega)
    · simpa [orient,hi] using r.neg vt vw g₃.1.symm (by omega) g₃.2
    · simpa [orient,hi] using r.neg vw vc g₂.1.symm (by omega) g₂.2
    · rw [show 2*(2*b-a)-b = 3*b-2*a by omega]
      exact h.2.2
  · exact .inl h

/-- Transferring an internal four to a proposed repair needs only the
tail of the positive ray. -/
theorem veto {A : RayMerge.Ray} {N : ℕ} (a₀ : N ≤ b) (b₀ : b < a)
    (d : Keeps (right f.symm) A N) (c : Clean A) : ¬ Four f b a := by
  rintro ⟨h,j,k⟩
  have carry (x y : ℤ) (u : N ≤ x) (v : N ≤ y) (t : f.symm x < f.symm y) :
      A x.toNat < A y.toNat := by
    apply d _ _ (by omega) (by omega)
    unfold right
    rwa [Int.toNat_of_nonneg (by omega : 0 ≤ x), Int.toNat_of_nonneg (by omega : 0 ≤ y)]
  exact c _ _ _ _ (by omega) (by omega)
    (carry _ _ a₀ (by omega) h) (carry _ _ (by omega) (by omega) j)
    (carry _ _ (by omega) (by omega) k)

end Erdos195.Rivet

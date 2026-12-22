import Erdos195.WinchSmooth
import Mathlib.Data.Finset.Max

/-!
# An exposed two-site fence at every independent rank cut

Only the two initial anchors need to be old. All other old sites
may be arbitrarily scattered. The entire exposed interval, not only
the eventual reflected site, misses the old set on the renewed mesh.
-/

namespace Erdos195.Winch
open Erdos195.RayMerge Finset

/-- At larger endpoints a usable pair can always be renewed. -/
theorem renew {y d m : ℕ} (p : Span y d)
    (l : y+2*d ≤ m) (r : m ≤ y+26*d) :
    Span (y+d) (m-(y+d)) ∨ Span y (m-y) := by
  obtain ⟨a,b,c⟩ := p
  by_cases e : 10*(y+d+1) ≤ 11*(m-(y+d))
  · exact .inl ⟨by omega,e,by omega⟩
  exact .inr ⟨by omega,b.trans (by omega),by omega⟩

structure Fence (B : Ray) (z g T y d : ℕ) : Prop where
  span : Span y d
  start : z ≤ y
  track : g ∣ y-z
  route : Route g d
  inner : B y ≤ T
  outer : B (y+d) ≤ T
  bare : ∀ m, y+2*d ≤ m → m ≤ y+26*d → d ∣ m-y → T < B m

variable {B : Ray} {z g T : ℕ}

theorem Fence.mesh {y d : ℕ} (e : Fence B z g T y d) : g ∣ d := e.route.1

/-- The right endpoint is maximized over pairs in a prescribed
residue class. The lower bound z and mesh g are not changed. -/
theorem fence (a : Function.Injective B) (p : Span z g)
    (i : B z ≤ T) (j : B (z+g) ≤ T) :
    ∃ y d, Fence B z g T y d := by
  let S : Set ℕ := {w | ∃ y d, Span y d ∧ z ≤ y ∧ g ∣ y-z ∧ Route g d ∧
    B y ≤ T ∧ B (y+d) ≤ T ∧ w = y+d}
  have fin : S.Finite := by
    refine ((Set.finite_Iic T).preimage a.injOn).subset ?_
    rintro w ⟨y,d,_,_,_,_,_,u,rfl⟩
    exact u
  have b : z+g ∈ S := ⟨z,g,p,le_rfl,by simp,Route.refl _,i,j,rfl⟩
  obtain ⟨w,u,big⟩ := exists_max_image fin.toFinset id
    ⟨z+g,fin.mem_toFinset.mpr b⟩
  obtain ⟨y,d,v,s,t,q,h,k,rfl⟩ := fin.mem_toFinset.mp u
  refine ⟨y,d,v,s,t,q,h,k,?_⟩
  intro m l r e
  apply lt_of_not_ge
  intro n
  have a' : 0 < d := v.pos
  have m' : m ∈ S := by
    rcases renew v l r with g'|g'
    · have a₁ : g ∣ (y+d)-z := by
        rw [show (y+d)-z = y-z+d by omega]
        exact Nat.dvd_add t q.1
      have a₂ : d ∣ m-(y+d) := by
        rw [show m-(y+d) = m-y-d by omega]
        exact Nat.dvd_sub e (dvd_refl _)
      exact ⟨_,_,g',by omega,a₁,q.trans (Route.interval a' a₂ (by omega) (by omega)),k,by rwa [Nat.add_sub_of_le (by omega)],by omega⟩
    exact ⟨_,_,g',s,t,q.trans (Route.interval a' e (by omega) (by omega)),h,by rwa [Nat.add_sub_of_le (by omega)],by omega⟩
  have : m ≤ y+d := big m (fin.mem_toFinset.mpr m')
  omega

end Erdos195.Winch

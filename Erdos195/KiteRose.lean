import Erdos195.KiteLog

/-! # A common side for all integral multipliers and all lattices through a vertex -/

namespace Erdos195.Kite

variable {p : Ranking} {d z : ℤ}

def Thin (p : Ranking) (z d : ℤ) :=
  ∀ K L : ℕ, ∃ x y : ℕ, L ≤ x ∧ 3*x+L < y ∧
    K*(Nat.log 3 x+1)*(y-3*x) ≤ x ∧ p (z+d*y) < p (z+d*x)

theorem Visit.thin {C K : ℕ} (u : Visit p z d (fun x => logWidth x/C))
    (v : K ≤ C) (a : 0 < C) (L : ℕ) :
    ∃ x y : ℕ, L ≤ x ∧ 3*x+L < y ∧ K*(Nat.log 3 x+1)*(y-3*x) ≤ x ∧
      p (z+d*y) < p (z+d*x) := by
  obtain ⟨x,y,h,r,s,m⟩ := u L
  dsimp only at s
  have b : y-3*x ≤ logWidth x/C := by omega
  have t := (Nat.le_div_iff_mul_le a).mp b
  refine ⟨x,y,h,by omega,?_,m⟩
  rw [mul_right_comm,mul_comm K]
  exact le_trans (Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _ v) t)) (log_cost x)

theorem rose (a : Function.Injective p) (h : FourFree p) (z : ℤ) :
    (∀ d : ℕ, 0 < d → Thin p z d) ∨ ∀ d : ℕ, 0 < d → Thin p z (-(d:ℤ)) := by
  unfold Thin
  by_contra! no
  obtain ⟨⟨d,v,K,L,f⟩,m,w,k,l,g⟩ := no
  have o := log_gauge.shrink (show 1 ≤ K+k+1 by omega)
  rcases compass a h z o with t|t
  · have := (t d v).thin (show K ≤ K+k+1 by omega) (by omega) L
    obtain ⟨x,y,i,j,r,s⟩ := this
    exact (f x y i j r).not_gt s
  obtain ⟨x,y,i,j,r,s⟩ := (t m w).thin (show k ≤ K+k+1 by omega) (by omega) l
  exact (g x y i j r).not_gt s

theorem permutation (f : ℕ ≃ ℤ) : HasMonotoneAP f 4 ∨
    (∀ z d : ℤ, d ≠ 0 → ∀ g, Gauge g → ∀ L, FarDrop (-1) g L (chart f.symm z d)) ∧
    (∀ z : ℤ, ∀ g, Gauge g →
      (∀ d : ℕ, 0 < d → Visit f.symm z d g) ∨ ∀ d : ℕ, 0 < d → Visit f.symm z (-(d:ℤ)) g) ∧
    (∀ z : ℤ, (∀ d : ℕ, 0 < d → Thin f.symm z d) ∨ ∀ d : ℕ, 0 < d → Thin f.symm z (-(d:ℤ))) := by
  apply or_iff_not_imp_left.mpr
  intro v
  have h := (fourFree_iff f).mpr v
  exact ⟨fun z _ d _ g => inside f.symm.injective h z d g,
    fun z _ g => compass f.symm.injective h z g,rose f.symm.injective h⟩

end Erdos195.Kite

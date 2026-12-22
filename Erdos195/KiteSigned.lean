import Erdos195.KiteSweep

/-! # Uniform signed-lattice consequences at a fixed absolute gauge -/

namespace Erdos195.Kite

open Erdos195.RayMerge Erdos195.Helm

def chart (p : Ranking) (z d : ℤ) : Ray := fun i => p (z+d*i)

def Visit (p : Ranking) (z d : ℤ) (g : ℕ → ℕ) := ∀ L, FarDrop 1 g L (chart p z d)

variable {p : Ranking} {g : ℕ → ℕ} {d : ℤ}

theorem left_drop (p : Ranking) (z d : ℤ) (w : Gauge g)
    (u : ∀ L, FarDrop 1 g L (RayMerge.left (fun i => p (z+d*i)))) :
    Visit p z (-d) g := by
  intro L
  obtain ⟨x,y,a,l,t,c⟩ := u (L+2)
  have := w.mono (show x ≤ x+1 by omega)
  refine ⟨x+1,y+1,by omega,by omega,by omega,?_⟩
  have e (i : ℕ) : chart p z (-d) (i+1) = RayMerge.left (fun i => p (z+d*i)) i := by
    simp [chart,RayMerge.left]
    congr 1
    ring
  rwa [e,e]

theorem signed (a : Function.Injective p) (h : FourFree p) (z : ℤ)
    (e : d ≠ 0) (w : Gauge g) : Visit p z d g ∨ Visit p z (-d) g := by
  let q : Ranking := fun i => p (z+d*i)
  have f : Function.Injective q := affine_inj a z e
  have u : FourFree q := affine_fourFree h z d
  obtain ⟨_,_,m⟩ := (merge_iff (right_inj f) (left_inj f)).mp
    ⟨q,f,u,Same.refl _,Same.refl _⟩
  exact (one (right_inj f) (left_inj f) m w).imp id (left_drop p z d w)

theorem inside (a : Function.Injective p) (h : FourFree p) (z : ℤ)
    (e : d ≠ 0) (w : Gauge g) (L : ℕ) :
    FarDrop (-1) g L (chart p z d) := by
  let q : Ranking := fun i => p (z+d*i)
  have f : Function.Injective q := affine_inj a z e
  have u : FourFree q := affine_fourFree h z d
  obtain ⟨m,_,_⟩ := (merge_iff (right_inj f) (left_inj f)).mp
    ⟨q,f,u,Same.refl _,Same.refl _⟩
  exact lower (right_inj f) (oneWay m) w L

theorem Visit.project {z : ℤ} {m C : ℕ} (a : 1 ≤ m) (b : m ≤ C) (w : Gauge g)
    (u : Visit p z (d*m) (fun x => g x/C)) : Visit p z d g := by
  intro L
  obtain ⟨x,y,l,i,j,c⟩ := u L
  have v := Nat.le_mul_of_pos_left x a
  have e := w.mono v
  have r : 0 < (y:ℤ)-3*x := by omega
  have k : (m:ℤ)*((y:ℤ)-3*x) ≤ g x := by
    have t : (C:ℤ)*(↑(g x/C):ℤ) ≤ g x := by
      exact_mod_cast Nat.mul_div_le (g x) C
    have h : (m:ℤ) ≤ C := by exact_mod_cast b
    nlinarith only [t,mul_le_mul_of_nonneg_right h r.le,
      mul_le_mul_of_nonneg_left j (Int.natCast_nonneg C)]
  refine ⟨m*x,m*y,by omega,?_,?_,?_⟩
  · have f : (1:ℤ) ≤ m := by exact_mod_cast a
    push_cast
    nlinarith
  · push_cast
    linarith
  simpa [chart,mul_assoc] using c

/-- Choose the side after fixing the gauge, but before *all*
sublattices through z and all lower bounds. -/
theorem compass (a : Function.Injective p) (h : FourFree p) (z : ℤ)
    (w : Gauge g) :
    (∀ d : ℕ, 0 < d → Visit p z d g) ∨ ∀ d : ℕ, 0 < d → Visit p z (-(d:ℤ)) g := by
  by_contra! no
  obtain ⟨⟨d,l,v⟩,m,r,t⟩ := no
  have u := w.shrink (show 1 ≤ d+m by omega)
  rcases signed a h z (show (d:ℤ)*m ≠ 0 by positivity) u with y|y
  · exact v (y.project r (by omega) w)
  rw [mul_comm,← neg_mul] at y
  exact t (y.project l (by omega) w)

end Erdos195.Kite

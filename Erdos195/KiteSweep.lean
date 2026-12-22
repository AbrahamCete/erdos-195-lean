import Erdos195.KiteMesh

/-! # Angular oscillation at every divergent width, with unbounded offset -/

namespace Erdos195.Kite

open Erdos195.RayMerge Erdos195.Helm

variable {A B : Ray} {g : ℕ → ℕ} {σ : ℤ}

theorem lower (a : Function.Injective A) (h : OneWay A) (p : Gauge g) (L : ℕ) :
    FarDrop (-1) g L A :=
  expand p (Or.inl rfl) (show L+2*0 < 2*(L+1) by omega) (by omega)
    (below (ray_inj a (by omega) _) (ray_clean h (by omega) _) (p.shrink (by omega)) L)

theorem upper (a : Function.Injective A) (b : Function.Injective B) (h : NoCross A B)
    (p : Gauge g) (L : ℕ) : FarDrop 1 g L A ∨ FarDrop 1 g L B := by
  let d := L+L+1
  have v : L+2*L < 2*d := by dsimp [d];omega
  have w : L < d := by omega
  have z : 0 < d := by omega
  exact (above (ray_inj a z L) (ray_inj b z L) (ray_link h rfl) (p.shrink (by omega)) L).imp
    (expand p (Or.inr rfl) v w) (expand p (Or.inr rfl) v w)

theorem FarDrop.mono {L K : ℕ} (u : FarDrop σ g K A) (l : L ≤ K) :
    FarDrop σ g L A := by
  obtain ⟨x,y,a,b,h,w⟩ := u
  exact ⟨x,y,l.trans a,by omega,h,w⟩

/-- At each gauge one of the two rays works for all lower bounds
on both the location and the additive offset. -/
theorem one (a : Function.Injective A) (b : Function.Injective B) (h : NoCross A B)
    (p : Gauge g) : (∀ L, FarDrop 1 g L A) ∨ ∀ L, FarDrop 1 g L B := by
  by_contra! no
  obtain ⟨⟨K,x⟩,L,y⟩ := no
  rcases upper a b h p (K+L) with u|u
  · exact x (u.mono (by omega))
  exact y (u.mono (by omega))

theorem sweep (a : Function.Injective A) (b : Function.Injective B) (h : NoCross A B)
    (p : Gauge g) {d z w : ℕ} (l : z+w+1=d) :
    (∀ L, FarDrop 1 g L (ray A d z)) ∨ ∀ L, FarDrop 1 g L (ray B d w) :=
  one (ray_inj a (by omega) _) (ray_inj b (by omega) _) (ray_link h l) p

/-- The forward sign is automatic, on each ray independently. -/
theorem rise (a : Function.Injective A) (s : Side σ) (p : Gauge g) (L : ℕ) :
    ∃ x y : ℕ, L ≤ x ∧ (L:ℤ) < σ*((y:ℤ)-3*x) ∧ σ*((y:ℤ)-3*x) ≤ g x ∧ A x < A y := by
  classical
  obtain ⟨t,c⟩ := p.unbounded (L+1)
  have v : ∃ n : ℕ, ∃ i : ℕ, L+t+1 ≤ i ∧ A i = n := ⟨_,_,le_rfl,rfl⟩
  obtain ⟨x,m,e⟩ := Nat.find_spec v
  let y := (3*(x:ℤ)+σ*(L+1)).toNat
  have g : L+1 ≤ g x := c.trans (p.mono (by omega))
  have b : x < y := by dsimp [y];rcases s with rfl|rfl <;> omega
  refine ⟨x,y,by omega,?_,?_,lt_of_le_of_ne ?_ (a.ne b.ne)⟩
  · dsimp [y];rcases s with rfl|rfl <;> omega
  · dsimp [y];rcases s with rfl|rfl <;> omega
  rw [e]
  exact Nat.find_min' v ⟨y,by omega,rfl⟩

end Erdos195.Kite

import Erdos195.FoamBunch

/-! # Long arithmetic runs of witness steps pinned to a single site -/

namespace Erdos195.Foam
open Erdos195.Cable Erdos195.Crane Finset

open Erdos195.RayMerge Erdos195.Bow

variable {A B : Ray} {k M y : ℕ} {S : Finset ℕ}

def Train (A B : Ray) (k y g N t : ℕ) :=
  ∀ i : ℕ, i ≤ N → Mark A B k (y+(k+1)*g*i) (t+g*i)

theorem Fan.train {g : ℕ} (v : Fan A k ((k+1)*g) (y+1))
    (i : Function.Injective A) (j : Function.Injective B) (h : NoCross A B)
    (p : 0 < k) (u : k ≤ 2) (N : ℕ) : Heavy (Train A B k y g N) := by
  let F (e : ℕ) := y+(k+1)*g*e
  let V := (range (N+1)).image F
  have lane : ∀ x ∈ V, x%((k+1)*g)=y%((k+1)*g) := by
    intro x g
    obtain ⟨e,_,rfl⟩ := mem_image.mp g
    exact Nat.add_mul_mod_self_left ..
  apply (v.bunch i j h p u lane).push (fun m t => (k+1)*t=m+(y+1)) (by intros;omega) 1
  rintro m ⟨_,_,a⟩
  have yv : y ∈ V := mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp [F]⟩
  obtain ⟨t,z,e,_⟩ := a _ yv
  have low : y+1 < t := z.1
  have wt := Nat.le_mul_of_pos_left t p
  refine ⟨t,e,by omega,by rw [add_mul,one_mul] at e;omega,fun b hb => ?_⟩
  obtain ⟨r,o,w,_⟩ := a _ (show F b ∈ V from mem_image.mpr ⟨b,mem_range.mpr (by omega),rfl⟩)
  have f : r=t+g*b := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<k+1)
    rw [mul_add,e,w]
    unfold F
    ring
  rwa [←f]

end Erdos195.Foam

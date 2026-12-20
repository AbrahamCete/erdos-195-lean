import Erdos195.JumpCone
import Erdos195.ConeCertificate

/-!
# An obligatory predecessor in the middle third

The turn at x is observed from the left anchor 0. No monotone
four is allowed, but triple tests only see the remote positive part
of the grid. In particular 0 need not belong to the same ray.
-/

namespace Erdos195.Cone
open Direction Directional

variable {R : RelationZ} {x : ℤ}

def AscendingFree (R : RelationZ) :=
  ∀ y t : ℤ, 0 < t → R y (y+t) → R (y+t) (y+2*t) → R (y+2*t) (y+3*t) → False

def Distant (R : RelationZ) (x : ℤ) := ∀ y t : ℤ, 0 < t →
  x ≤ 39*y → 39*(y+2*t) ≤ 195*y-x → R (y+2*t) (y+t) → R (y+t) y → False

private theorem grid (h : Line R) (hf : AscendingFree R) (hd : Distant R x)
    {D : ℤ} (hD : 0 < D) (hx : x < 39*D) (hj : Jump R (37*D) D) :
    R (13*D) 0 ∨ R (15*D) 0 := by
  by_contra hn
  obtain ⟨hl,hr⟩ := not_or.mp hn
  have ho := (h.total (by omega : (13:ℤ)*D ≠ 0)).resolve_left hl
  have hp := (h.total (by omega : (15:ℤ)*D ≠ 0)).resolve_left hr
  apply impossible
  refine ⟨fun i j => R (i*D) (j*D),
    h.pull (s := fun i => i*D) (fun _ _ he => mul_right_cancel₀ hD.ne' he),?_,?_,?_⟩
  · intro a b hab
    obtain ⟨h₁,h₂⟩ := hj
    rw [show 37*D+D = 38*D by omega] at h₁ h₂
    rw [show 37*D+2*D = 39*D by omega] at h₂
    rcases hab with ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa only [zero_mul] using ho
    · simpa only [zero_mul] using hp
    · exact h₁
    · exact h₂
  · intro a b hb ha _ hc
    have H₁ : D ≤ a*D := le_mul_of_one_le_left hD.le ha
    have H₂ := mul_le_mul_of_nonneg_right hc hD.le
    rw [add_mul,mul_assoc,mul_assoc] at H₂
    have he := hd (a*D) (b*D) (by positivity) (by omega) (by omega)
    simp only [add_mul,mul_assoc]
    exact he
  · intro a b hb _ _
    simp only [add_mul,mul_assoc]
    exact hf _ _ (by positivity)

theorem observer (h : Line R) (hf : AscendingFree R) (hd : Distant R x)
    (hx : 4000000 ≤ x) (ho : x%2 = 1) (hj : Jump R x 1) :
    ∃ z : ℤ, z%2 = 1 ∧ x ≤ 3*z ∧ 2*z < x ∧ R z 0 := by
  let t := 2*(x/166212)+1
  let D := 2187*t
  have ht : 0 < t := by unfold t; omega
  have hp : t%2 = 1 := by unfold t; omega
  have hD : 0 < D := by unfold D; omega
  have h₀ : 37*D ≤ x := by unfold D t; omega
  have h₁ : x < 39*D := by unfold D t; omega
  have he : D%2 = 1 := by unfold D; omega
  have w : Window R (15*D) (61*D) :=
    ⟨h,fun a b _ hb _ => hd a b hb (by omega) (by omega),
      fun a b _ hb _ => hf a b hb⟩
  rcases grid h hf hd hD h₁ (w.observers hj rfl ht hp ho h₀ h₁) with hc | hc
  · exact ⟨13*D,by omega,by omega,by omega,hc⟩
  · exact ⟨15*D,by omega,by omega,by omega,hc⟩

end Erdos195.Cone

import Erdos195.EndpointForcing

/-! # Exact window radius for the central implication -/

namespace Erdos195.Endpoint
open Chord

def sample : List ℤ :=
  [-1, -21, 13, -11, -12, -16, 4, 12, 16, 15, 14, 5, 2, -14, 9, -15, -6, -22,
   -19, -20, -5, 7, 3, -13, -17, -18, -3, -8, -7, -10, -9, -2, 0, 1, -4, 8,
   10, 20, 21, 22, 18, 19, 11, 6, 17]

private def r := Radius.fromWord sample

private def Check (x h e : ℤ) : Prop :=
  let w := x+3*h+e;
  -22 ≤ w → w ≤ 22 →
    ¬ Rise r x (x+h) (x+2*h) w ∧ ¬ Rise r w (x+2*h) (x+h) x

private instance (x h e : ℤ) : Decidable (Check x h e) := by
  unfold Check Rise
  infer_instance

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem clock :
    ∀ i ∈ List.range 45, ∀ j ∈ List.range 11, ∀ k ∈ List.range 3,
      Check ((i:ℤ)-22) ((j:ℤ)-5) ((k:ℤ)-1) := by decide +kernel

private theorem tested {x y z w : ℤ} (hx : Band (-22) 22 x) (hw : Band (-22) 22 w)
    (ht : Tilt 5 x y z w) :
    ¬ Rise r x y z w ∧ ¬ Rise r w z y x := by
  unfold Band at *
  unfold Tilt at ht
  simp only [abs_le] at ht
  let i := (x+22).toNat
  let j := (y-x+5).toNat
  let k := (y+w-z-z+1).toNat
  have hi : (i:ℤ) = x+22 := by unfold i; omega
  have hj : (j:ℤ) = y-x+5 := by unfold j; omega
  have hk : (k:ℤ) = y+w-z-z+1 := by unfold k; omega
  have h := clock i (List.mem_range.mpr (by omega)) j (List.mem_range.mpr (by omega))
    k (List.mem_range.mpr (by omega))
  unfold Check at h
  dsimp only at h
  rw [show (i:ℤ)-22=x by omega, show x+3*((j:ℤ)-5)+(k-1:ℤ) = w by omega,
    show x+((j:ℤ)-5)=y by omega, show x+2*((j:ℤ)-5)=z by omega] at h
  exact h hw.1 hw.2

theorem clean_sample : ¬ Hit r (-22) 22 5 := by
  rintro ⟨x,y,z,w,hx,_,_,hw,ht|ht,hr⟩
  · exact (tested hx hw ht).1 hr
  exact (tested hw hx ht).2 hr

/-- Without assuming global avoidance, 23 is the least symmetric radius
forcing a hit of mesh at most five from a central unit rise. -/
theorem sharp :
    IsLeast {R : ℕ | ∀ p : Ranking, Function.Injective p →
      p (-1) < p 0 → p 0 < p 1 → Hit p (-R) R 5} 23 := by
  constructor
  · intro p hp h₁ h₂
    exact (witness (x := 0) hp (Or.inl ⟨h₁,h₂⟩)).widen (by omega) (by omega) le_rfl
  intro R h
  by_contra ht
  have hr := h r (Radius.fromWord_inj _) (by decide) (by decide)
  exact clean_sample (hr.widen (by omega) (by omega) le_rfl)

end Erdos195.Endpoint

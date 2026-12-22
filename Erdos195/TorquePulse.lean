import Erdos195.TorqueModel
import Erdos195.SprocketPeak

/-!
# Opposite old-to-fresh switches

The target i−h and its reflection i+h are both fresh at the fixed
cut. The ray beyond the target has a turn at i−2h. The sign of v,
not a convention about the order on a ray, specifies the direction.
-/

namespace Erdos195.Torque
open Sprocket

def Pulse (p : Ranking) (T : ℕ) (v : ℤ) : Prop :=
  ∃ (i h : ℤ) (n : ℕ), Shape i h v n ∧
    p (i-2*h) < p (i-h) ∧ T < p (i-h) ∧ T < p (i+h)

variable {p : Ranking} {T : ℕ} {v : ℤ}

theorem safe (a : Function.Injective p) (b : Peak p T) (c : FourFree p) :
    Safe (frame a b) := by
  intro i j k l q
  obtain ⟨x,y,z,w,d,e,_⟩ := q
  change mark p T i < mark p T j → mark p T j < mark p T k →
    mark p T k < mark p T l → False
  rw [lower x,lower y,lower z,lower w]
  intro u s t
  have h := c i j (by omega)
  rw [show 2*j-i = k by omega,show 3*j-2*i = l by omega] at h
  exact h (by omega) (by omega)

theorem exposed (a : Function.Injective p) (b : Peak p T) (c : FourFree p)
    {s : List ℤ} (test : ∀ f, Safe f → Blank f s → False) :
    ∃ v ∈ s, Pulse p T v := by
  by_contra n
  apply test (frame a b) (safe a b c)
  rintro i h v m _ _ _ ⟨e,q,rfl,rfl,rfl⟩
  have ⟨r,_,t,_⟩ := q
  change mark p T (i-2*h) < mark p T (i-h) → mark p T 64 < mark p T (i-h) →
    mark p T 64 < mark p T (i+h) → False
  rw [lower (show (i-2*h).natAbs ≤ 54 by omega),lower (show (i-h).natAbs ≤ 54 by omega),
    lower (show (i+h).natAbs ≤ 54 by omega),upper]
  intro x y z
  exact n ⟨v,e,i,h,m,q,by omega,by omega,by omega⟩

def flip (p : Ranking) : Ranking := fun i => p (-i)

theorem flip_inj (a : Function.Injective p) : Function.Injective (flip p) :=
  fun _ _ h => neg_injective (a h)

theorem flip_free (f : FourFree p) : FourFree (flip p) := by
  intro i j h
  unfold flip
  have t := f (-i) (-j) h
  rw [show 2*(-j)-(-i) = -(2*j-i) by omega,
    show 3*(-j)-2*(-i) = -(3*j-2*i) by omega] at t
  exact t

theorem flip_peak (b : Peak p T) : Peak (flip p) T where
  old := fun i h => b.old (-i) (by simpa)
  wide := by
    intro i h w x y z
    have e : Width (-i) h := by
      obtain ⟨l,m,r,s,t,u⟩ := w
      refine ⟨l,m,by simpa,?_,by simpa,?_⟩
      · rw [show -i-h = -(i+h) by omega,Int.natAbs_neg]
        exact u
      rw [show -i+h = -(i-h) by omega,Int.natAbs_neg]
      exact s
    apply b.wide (-i) h e _ y
    · rwa [show -i+h = -(i-h) by omega]
    rwa [show -i-h = -(i+h) by omega]

theorem Pulse.flip (h : Pulse (Torque.flip p) T v) : Pulse p T (-v) := by
  obtain ⟨i,k,n,⟨a,b,c,d⟩,x,y,z⟩ := h
  refine ⟨-i,-k,n,⟨by simpa,by simpa,by simpa,by rw [neg_mul,d]⟩,?_⟩
  rw [show -i-2*(-k) = -(i-2*k) by omega,show -i- -k = -(i-k) by omega,
    show -i+ -k = -(i+k) by omega]
  exact ⟨x,y,z⟩

end Erdos195.Torque

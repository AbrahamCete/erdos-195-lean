import Erdos195.FoamSigned

/-! # Two-sided runs at the same landing, centered at any desired anchor -/

namespace Erdos195.Foam
open Erdos195.Cable Erdos195.Crane Finset

open Erdos195.RayMerge Erdos195.Bow

variable {p : Ranking} {x z d : ℤ} {k g y : ℕ}

/-- Negative and positive anchor shifts around one center, with an
actual positive step at each shift. -/
def Crown (p : Ranking) (x d : ℤ) (k g N t : ℕ) :=
  ∀ i : ℤ, |i| ≤ (N:ℤ) → ∃ s : ℕ, (s:ℤ) = t-g*i ∧
    Word p (x+d*((k+1:ℤ)*g*i)) d k s

def Flush (p : Ranking) (x d : ℤ) (k g : ℕ) :=
  ∀ N : ℕ, Heavy (Crown p x d k g N)

theorem flush (h : ∀ i : ℤ, Strong p (x+d*((k+1:ℤ)*g*i)) d k g) :
    Flush p x d k g := by
  intro N v
  apply h N (2*N)
  refine (v.pull (by decide : 0<1) (g*N)).mono ?_
  intro t u i l
  let j := ((N:ℤ)-i).toNat
  have b := abs_le.mp l
  have e : (j:ℤ) = N-i := by unfold j;omega
  refine ⟨t+g*j,?_,?_⟩
  · push_cast;rw [e];ring
  convert u j (by omega) using 1
  push_cast;rw [e];ring

theorem Flush.word (v : Flush p x d k g) : Heavy (Word p x d k) := by
  apply (v 0).mono
  intro t u
  obtain ⟨s,e,w⟩ := u 0 (by simp)
  have f : s=t := by simpa using e
  simpa [f] using w

theorem Crown.endpoints {N t : ℕ} (u : Crown p x d k g N t) {i : ℤ} (l : |i| ≤ (N:ℤ)) :
    ∃ s : ℕ, Word p (x+d*((k+1:ℤ)*g*i)) d k s ∧
      x+d*((k+1:ℤ)*g*i)+d*((k+1:ℤ)*s)=x+d*((k+1:ℤ)*t) := by
  obtain ⟨s,e,w⟩ := u i l
  exact ⟨s,w,by rw [e];ring⟩

end Erdos195.Foam

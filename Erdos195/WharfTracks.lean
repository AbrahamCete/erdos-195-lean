import Erdos195.WharfHarvest

/-! # Two independent tracks for the common step and all exterior sites -/

namespace Erdos195.Wharf
open Finset Erdos195.RayMerge

abbrev Slot := ℕ × ℕ

def slots (I : Finset ℕ) (r : ℕ) := I ×ˢ range (r+1)

/-- Slot zero keeps the step itself. Positive slots contribute one
point on each ray, tracked separately since the rays are disjoint. -/
def track (b : Bool) (z : Slot) (y : ℕ) : Slot :=
  match z with
  | (x,0) => (0,stride x y)
  | (x,i+1) => (1,if b then site y x i else site x y i)

theorem track_inj (b : Bool) (z : Slot) : Function.Injective (track b z) := by
  obtain ⟨x,_|i⟩ := z
  · intro y w h
    simpa [track,stride] using h
  intro y w h
  cases b
  · exact inject x i (congrArg Prod.snd h)
  exact inject' x i (congrArg Prod.snd h)

private theorem separate {i j y w : ℕ} (u : y < w) (h : i*w+j*y = j*w+i*y) : i = j := by
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le u.le
  rw [e,mul_add,mul_add] at h
  exact Nat.eq_of_mul_eq_mul_right (show 0 < d by omega) (by omega)

private theorem rigid {y w : ℕ} (b : Bool) (z z' : Slot) (u : y < w)
    (h : track b z y = track b z' y) (g : track b z w = track b z' w) : z = z' := by
  obtain ⟨x,_|i⟩ := z <;> obtain ⟨a,_|j⟩ := z'
  · simpa [track,stride] using h
  · simp [track] at h
  · simp [track] at h
  have e : i = j := by
    apply separate u
    cases b <;> simp only [track,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq,true_and,
      site,stride] at h g <;> nlinarith only [h,g]
  subst j
  have l : x = a := by
    cases b
    · exact inject' y i (congrArg Prod.snd h)
    exact inject y i (congrArg Prod.snd h)
  rw [l]

theorem single_hit {z z' : Slot} (a : z ≠ z') (b : Bool) (Y : Finset ℕ) :
    #{y ∈ Y | track b z y = track b z' y} ≤ 1 := by
  apply card_le_one.mpr
  intro y h w g
  rcases lt_trichotomy y w with u|u|u
  · exact (a (rigid b z z' u (mem_filter.mp h).2 (mem_filter.mp g).2)).elim
  · exact u
  exact (a (rigid b z z' u (mem_filter.mp g).2 (mem_filter.mp h).2)).elim

end Erdos195.Wharf

import Erdos195.SparGrid
import Erdos195.MastChord

/-! # Comparing a fixed edited double on a chart with a radial bound -/

namespace Erdos195.Helm
open Erdos195.Keel Erdos195.Mast Erdos195.RayMerge

/-- Only increasing time along positive spatial progressions is excluded. -/
def OneWay (A : Ray) :=
  ∀ {a b c d : ℕ}, 0 < a → a < b → a+c = 2*b → b+d = 2*c →
    A a < A b → A b < A c → A c < A d → False

/-- All sufficiently separated pairs on a tail have the forward order. -/
def Far (M T : ℕ) (A : Ray) :=
  ∀ {x y : ℕ}, T ≤ x → M*x ≤ y → A x < A y

variable {A : Ray} {M m T W t i b V : ℕ}

theorem oneWay (a : RayMerge.Clean A) : OneWay A :=
  fun {i j k l} _ _ u v => a i j k l (by omega) (by omega)

/-- Spatial site of column t on rung i. Neighbouring rungs differ by a factor 3/2. -/
def point (m i t : ℕ) := 2*rung 2 m i*t

theorem point_next (h : i < m) (t : ℕ) :
    point m (i+1) t = 3*rung 2 m i*t := by
  unfold point
  rw [rung.up h]

theorem point_first (m t : ℕ) : point m 0 t = 2*2^m*t := by
  simp [point,rung]

theorem point_last (m t : ℕ) : point m m t = 2*3^m*t := by
  simp [point,rung]

theorem point_bound (hi : i ≤ m) (t : ℕ) :
    point m i t ≤ 2*(2^m*3^m)*t := by
  have := rung.cap (show 0<2 by decide) hi
  unfold point
  gcongr

/-- The first rung crossing a *fixed* timestamp, not just a rising comparison. -/
def Leap (A : Ray) (m V i t : ℕ) :=
  A (point m i t) < V ∧ V ≤ A (point m (i+1) t)

theorem leap (lo : A (point m 0 t) < V) (hi : V ≤ A (point m m t)) :
    ∃ i : Fin m, Leap A m V i t := by
  by_contra! h
  have all (j : ℕ) (hj : j ≤ m) : A (point m j t) < V := by
    induction j with
    | zero => exact lo
    | succ j ih =>
      apply lt_of_not_ge
      exact fun q => h ⟨j,hj⟩ ⟨ih (by omega),q⟩
  exact (all m le_rfl).not_ge hi

end Erdos195.Helm

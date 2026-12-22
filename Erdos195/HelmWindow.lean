import Erdos195.HelmBarrier

/-! # A finite exact doubling inversion, with no reflection or periodicity hypothesis -/

namespace Erdos195.Helm
open Erdos195.Keel Erdos195.Mast Erdos195.RayMerge

variable {A : Ray} {M m T W V b d i : ℕ}

theorem obstruction (f : OneWay A) (a : Function.Injective A)
    (u : Far M 1 A) (p : 0 < M) (hi : i < m)
    (hd : 0 < d) (cost : 6*M*d < b)
    (v : ∀ j : ℕ, j < 11 → b+d*j ≤ T+W ∧ Leap A m V i (b+d*j))
    (ok : ∀ x : ℕ, 0 < x → x ≤ 2^m*3^m*(T+W) → ¬ A (2*x) < A x) : False := by
  let c (j : ℕ) := point m i (b+d*j)
  have w (j : ℕ) (lo : 1 ≤ j) (up : j ≤ 7) : A (c j) < A (c (j+3)) := by
    have h := (v j (by omega)).2
    have l := (v (j-1) (by omega)).2
    rw [show b+d*(j-1) = b+d*j-d by
      rw [Nat.mul_sub,mul_one]; have := Nat.le_mul_of_pos_right d lo;omega] at l
    have z := (v (j+3) (by omega)).1
    rw [mul_add d,←add_assoc] at z
    let x := rung 2 m i*(b+d*j+3*d)
    have xp : 0 < x := by
      have := rung.pos (show 0<2 by decide) m i
      unfold x;positivity
    have xc : x ≤ 2^m*3^m*(T+W) := by
      have := rung.cap (show 0<2 by decide) hi.le
      rw [mul_comm d 3] at z
      unfold x;gcongr
    have high := lt_of_le_of_ne (le_of_not_gt (ok x xp xc)) (a.ne (by omega))
    unfold c
    rw [mul_add d j 3,←add_assoc,mul_comm d 3]
    refine Leap.move f a u p hi hd (by omega) h l ?_
    unfold point
    rw [mul_assoc]
    exact high
  have bp : 0 < b := by omega
  have rp := rung.pos (show 0<2 by decide) m i
  refine f ?_ ?_ ?_ ?_ (w 1 le_rfl (by decide)) (w 4 (by decide) (by decide))
    (w 7 (by decide) le_rfl)
  · unfold c point;positivity
  · unfold c point;gcongr;omega
  · unfold c point;ring
  · unfold c point;ring

/-- Under any fixed radial bound on a one-way four-free chart, an exact
doubling inversion occurs in a uniformly bounded positive window. -/
theorem window (M : ℕ) (p : 0 < M) :
    ∃ H, 0 < H ∧ ∀ {A : Ray}, OneWay A → Function.Injective A → Far M 1 A →
      ∃ x : ℕ, 0 < x ∧ x ≤ H ∧ A (2*x) < A x := by
  obtain ⟨m,mp,q⟩ := stretch (show 2<3 by decide) (by decide) (2*M*M)
  obtain ⟨W,color⟩ := Barrage.colour_interval 11 (Fin m)
  let T := 6*M*W+W+1
  have e : W < T := by unfold T;omega
  have tp : 0 < T := by omega
  refine ⟨2^m*3^m*(T+W),by positivity,?_⟩
  intro A ca ha u
  obtain ⟨V,s⟩ := barrier u p q e
  obtain ⟨b,d,i,lb,hd,le,hi,w⟩ := stripe s mp color
  have small : 6*M*d < b := by
    have := Nat.mul_le_mul_left (6*M) le;unfold T at lb;omega
  by_contra! h
  exact obstruction ca ha u p hi hd small w (fun x x1 x2 => (h x x1 x2).not_gt)

end Erdos195.Helm

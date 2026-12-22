import Erdos195.MastPanel

/-! # Every admissible column must drop at one rung -/

namespace Erdos195.Mast
open Erdos195.Keel

variable {j g K A B C m n W T l t i D : ℕ} {u : Bool} {r : ℕ → ℕ → Prop}

/-- Use a common clearing denominator for all columns. -/
structure Scene (j g : ℕ) (u : Bool) (K A B C m n W T l D : ℕ) (r : ℕ → ℕ → Prop) : Prop where
  panel : Panel j g u K A B C m n W T l
  order : Chart r
  pos : 0 < D
  first : clear A C l ∣ D
  last : clear A C n ∣ D
  covers : Safe j u K (C^l*D) r

theorem Scene.early (s : Scene j g u K A B C m n W T l D r) (ht : T ≤ t) (hu : t ≤ T+W)
    (hi : i ≤ m) : r (A^l*D) (mark g A B l m i t 1*D) := by
  have v := s.panel
  obtain ⟨hl,hh⟩ := v.sizes hi ht hu (q := 1) (by decide) (by decide)
  have a := v.compare
  have b := lt_of_lt_of_le a.1 (a.2.trans hl)
  refine v.sector.chain s.order s.covers v.room a.1 b s.pos s.first
    (Nat.mul_le_mul_right _ hh) ?_ ?_
  · rw [mul_comm (B^l)];exact Nat.mul_le_mul_left _ hl
  rw [mul_comm (C^l)]
  exact Nat.mul_le_mul_left _ hh

theorem Scene.late (s : Scene j g u K A B C m n W T l D r) (ht : T ≤ t) (hu : t ≤ T+W) :
    r (mark g A B l m 0 t g*D) (mark g A B l m m t g*D) := by
  have v := s.panel
  have h := v.endpoints ht
  have p := v.compare.1
  have e := v.pair
  exact v.sector.chain s.order s.covers v.depth (by unfold mark;positivity)
    (by unfold mark;positivity) s.pos s.last
    (Nat.mul_le_mul_right _ (v.sizes le_rfl ht hu v.path (by omega)).2) h.1 h.2

theorem Scene.step (s : Scene j g u K A B C m n W T l D r) (ht : T ≤ t) (hu : t ≤ T+W) :
    ∃ i < m, r (mark g A B l m i t g*D) (mark g A B l m i t (g+1)*D) := by
  by_contra! h
  have back (i) (hi : i < m) :
      r (mark g A B l m (i+1) t g*D) (mark g A B l m i t g*D) := by
    have e : mark g A B l m (i+1) t g = mark g A B l m i t (g+1) := by
      unfold mark
      rw [←mul_assoc,rung.up hi,mul_assoc]
    have p : mark g A B l m i t g < mark g A B l m i t (g+1) :=
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by omega) (s.panel.move ht i)) _
    rw [e]
    exact (s.order.total (Nat.mul_lt_mul_of_pos_right p s.pos).ne).resolve_left (h i hi)
  have sweep (z) (hz : z ≤ m) (hp : 0 < z) :
      r (mark g A B l m z t g*D) (mark g A B l m 0 t g*D) := by
    induction z,hp using Nat.le_induction with
    | base => exact back 0 hz
    | succ i _ ih => exact s.order.trans (back i hz) (ih (by omega))
  exact s.order.asymm (s.late ht hu) (sweep m le_rfl s.panel.rise)

theorem Scene.drop (s : Scene j g u K A B C m n W T l D r) (ht : T ≤ t) (hu : t ≤ T+W) :
    ∃ i < m, r (mark g A B l m i t (j+1)*D) (mark g A B l m i t j*D) := by
  obtain ⟨i,hi,e⟩ := s.step ht hu
  have p : mark g A B l m i t j < mark g A B l m i t (j+1) :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by omega) (s.panel.move ht i)) _
  refine ⟨i,hi,(s.order.total (Nat.mul_lt_mul_of_pos_right p s.pos).ne).resolve_left ?_⟩
  intro q
  have w := s.panel.move ht i
  have u₁ := s.early ht hu hi.le
  have a : A^l < mark g A B l m i t 1 := by unfold mark;omega
  have no := s.order.safe (Nat.mul_lt_mul_of_pos_right a s.pos)
    (c := mark g A B l m i t 2*D) (d := mark g A B l m i t 3*D)
    (by unfold mark;ring) (by unfold mark;ring) u₁
  have f := s.panel.pair
  have l := s.panel.leg
  have g' := s.panel.path
  rcases (show j=1 ∧ g=2 ∨ j=2 ∧ g=1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact no q e
  exact no e q

end Erdos195.Mast

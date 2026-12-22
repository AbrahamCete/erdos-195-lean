import Erdos195.MastWeave
import Erdos195.FiniteColours

/-! # Finite angular oscillation on both sides of 2 and 3/2 -/

namespace Erdos195.Mast
open Erdos195.Keel

variable {q g K A B C m n W T l D : ℕ} {r : ℕ → ℕ → Prop}

theorem Scene.impossible (s : Scene q g true K A B C m n W T l D r)
    (col : ∀ F : ℕ → Fin m, ∃ a d : ℕ, ∃ c : Fin m, 0 < d ∧ d ≤ W ∧
      ∀ i : ℕ, i < 4 → a+d*i < W ∧ F (a+d*i) = c) : False := by
  have pick (j : ℕ) : ∃ i : Fin m,
      r (mark g A B l m i (T+min j W) (q+1)*D) (mark g A B l m i (T+min j W) q*D) := by
    obtain ⟨i,hi,e⟩ := s.drop (Nat.le_add_right T (min j W))
      (Nat.add_le_add_left (min_le_right j W) T)
    exact ⟨⟨i,hi⟩,e⟩
  choose F hF using pick
  obtain ⟨a,d,i,hd,_,h⟩ := col F
  let L (j : ℕ) := mark g A B l m i (T+(a+d*j)) q*D
  have rise (j : ℕ) (hj : j < 3) : r (L j) (L (j+1)) := by
    obtain ⟨bd,he⟩ := h (j+1) (by omega)
    have drop := hF (a+d*(j+1))
    rw [min_eq_left bd.le,he] at drop
    exact s.carry (Nat.le_add_right T (a+d*j)) (Nat.add_le_add_left bd.le T)
      (by rw [mul_add,mul_one];omega) i.isLt drop
  have rp := rung.pos s.panel.path m i
  have bp := s.panel.compare.1.trans_le s.panel.compare.2
  have dp := s.pos
  exact s.order.safe
    (show L 0 < L 1 by
      unfold L mark
      apply Nat.mul_lt_mul_of_pos_right _ dp
      apply Nat.add_lt_add_left
      apply Nat.mul_lt_mul_of_pos_left _ s.panel.leg
      apply Nat.mul_lt_mul_of_pos_left _ rp
      apply Nat.mul_lt_mul_of_pos_left _ bp
      omega)
    (by unfold L mark; ring) (by unfold L mark; ring)
    (rise 0 (by decide)) (rise 1 (by decide)) (rise 2 (by decide))

theorem Scene.impossible_below (s : Scene q g false K A B C m n W T l D r) : False := by
  obtain ⟨i,hi,e⟩ := s.drop (t := T) le_rfl (Nat.le_add_right ..)
  have := s.panel.pair
  have := s.panel.path
  have cap := (s.panel.sizes hi.le le_rfl (Nat.le_add_right ..) (Nat.succ_pos q)
    (by omega)).2
  exact s.order.asymm (s.covers.zoom s.pos (s.panel.below le_rfl i)
    (Nat.mul_le_mul_right _ cap)) e

/-- At each of the two outer slopes of an AP based near the origin,
a prescribed orientation recurs on either side, within a finite horizon. -/
theorem arc (q K : ℕ) (u : Bool) (hk : 0 < K) (hq : 0 < q) (hq' : q ≤ 2) :
    ∃ H : ℕ, 0 < H ∧ ∀ {r : ℕ → ℕ → Prop}, Chart r →
      ∃ a b : ℕ, Arc q u K a b ∧ b ≤ H ∧ r b a := by
  obtain ⟨A,B,C,s⟩ := sector q K u hq
  let g := 3-q
  have hg : 0 < g := by unfold g;omega
  obtain ⟨n,m,hn,hm,h⟩ := s.chord hg
  obtain ⟨W,col⟩ := Barrage.colour_interval 4 (Fin m)
  obtain ⟨T,l,v⟩ := s.panel h hq hg (by unfold g;omega) hn hm W
  let D := clear A C l * clear A C n
  have hp : 0 < D := Nat.mul_pos (s.clear_pos l) (s.clear_pos n)
  have hc : 0 < C := by have := s.span;omega
  refine ⟨C^l*D,by positivity,?_⟩
  intro r hr
  by_contra! h
  have w : Scene q g u K A B C m n W T l D r := by
    refine ⟨v,hr,hp,dvd_mul_right _ _,dvd_mul_left _ _,?_⟩
    intro x y g hy
    exact (hr.total (g.ascend hk).ne).resolve_right (h x y g hy)
  cases u
  · exact w.impossible_below
  exact w.impossible col

theorem window (K : ℕ) :
    ∃ H : ℕ, 0 < H ∧ ∀ {r : ℕ → ℕ → Prop}, Chart r →
      ∃ a b : ℕ, Above K a b ∧ b ≤ H ∧ r b a := by
  obtain ⟨H,hp,f⟩ := arc 1 (K+1) true (Nat.succ_pos _) (by decide) (by decide)
  refine ⟨H,hp,fun hr => ?_⟩
  obtain ⟨a,b,g,w,z⟩ := f hr
  simp only [Arc,one_mul,one_add_one_eq_two,↓reduceIte] at g
  exact ⟨a,b,⟨g.1,g.2.1,lt_of_le_of_lt (by gcongr;omega) g.2.2⟩,w,z⟩

end Erdos195.Mast

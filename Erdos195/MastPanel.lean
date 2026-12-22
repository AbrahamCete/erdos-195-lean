import Erdos195.MastChord

/-! # One common anchor on a whole interval of ladders -/

namespace Erdos195.Mast
open Erdos195.Keel

structure Panel (j g : ℕ) (u : Bool) (K A B C m n W T l : ℕ) : Prop where
  sector : Sector j u K A B C
  fit : Chord g A B C n m
  leg : 0 < j
  path : 0 < g
  pair : j+g = 3
  depth : 0 < n
  rise : 0 < m
  room : 0 < l
  wide : B^n ≤ T
  near : K*(j*(j+1))*W+K < T
  cap : (3*(g^m*(g+1)^m)*(T+W)+1)*B^l < C^l

def mark (g A B l m i t q : ℕ) := A^l+q*(rung g m i*(B^l*t))

variable {j g K A B C m n W T l i t : ℕ} {u : Bool}

theorem Sector.panel (s : Sector j u K A B C) (h : Chord g A B C n m)
    (hj : 0 < j) (hg : 0 < g) (eq : j+g = 3)
    (hn : 0 < n) (hm : 0 < m) (W : ℕ) :
    ∃ T l : ℕ, Panel j g u K A B C m n W T l := by
  let T := B^n + K*(j*(j+1))*W+K+1
  have a := s.pos
  have b := s.lo
  have c := s.span
  obtain ⟨l,hl,e⟩ := stretch (show B<C by omega) (by omega) (3*(g^m*(g+1)^m)*(T+W)+1)
  exact ⟨T,l,s,h,hj,hg,eq,hn,hm,hl,by unfold T;omega,by unfold T;omega,e⟩

theorem Panel.compare (v : Panel j g u K A B C m n W T l) : 0 < A^l ∧ A^l ≤ B^l := by
  have := v.sector.pos
  exact ⟨by positivity,Nat.pow_le_pow_left v.sector.lo.le _⟩

theorem Panel.move (v : Panel j g u K A B C m n W T l) (ht : T ≤ t) (i : ℕ) :
    0 < rung g m i*(B^l*t) := by
  have h := v.compare
  have := v.near
  exact Nat.mul_pos (rung.pos v.path m i) (Nat.mul_pos (h.1.trans_le h.2) (by omega))

theorem Panel.sizes (v : Panel j g u K A B C m n W T l) (hi : i ≤ m)
    (ht : T ≤ t) (hu : t ≤ T+W) {q : ℕ} (p : 0 < q) (e : q ≤ 3) :
    B^l ≤ mark g A B l m i t q ∧ mark g A B l m i t q ≤ C^l := by
  have x := v.compare
  have y := v.near
  have tt : B^l ≤ B^l*t := Nat.le_mul_of_pos_right _ (by omega)
  have he := tt.trans (Nat.le_mul_of_pos_left _ (rung.pos v.path m i))
  refine ⟨(he.trans (Nat.le_mul_of_pos_left _ p)).trans (Nat.le_add_left _ _),?_⟩
  apply le_trans _ v.cap.le
  unfold mark
  calc
    _ ≤ B^l+3*((g^m*(g+1)^m)*(B^l*(T+W))) := by
      have := x.2;have := rung.cap v.path hi;gcongr
    _ = _ := by ring

theorem Panel.endpoints (v : Panel j g u K A B C m n W T l) (ht : T ≤ t) :
    B^n*mark g A B l m 0 t g ≤ A^n*mark g A B l m m t g ∧
      A^n*mark g A B l m m t g ≤ C^n*mark g A B l m 0 t g := by
  have x := v.compare
  obtain ⟨a,b⟩ := v.fit
  have e : B^n*A^l ≤ B^l*t := by rw [mul_comm];exact Nat.mul_le_mul x.2 (v.wide.trans ht)
  have r := v.sector.lo
  have h := v.sector.span
  have y := Nat.mul_le_mul_right (A^l) (Nat.pow_le_pow_left (by omega : A ≤ C) n)
  simp only [mark,rung,Nat.sub_zero,Nat.sub_self,pow_zero,mul_one,one_mul]
  constructor
  · have z := Nat.mul_le_mul_right (g*(B^l*t)) (Nat.succ_le_of_lt a)
    have w := Nat.le_mul_of_pos_left (B^l*t) v.path
    rw [Nat.succ_eq_add_one] at z
    linarith only [e,z,w,Nat.zero_le (A^n*A^l)]
  · have z := Nat.mul_le_mul_right (g*(B^l*t)) b
    linarith only [z,y]

end Erdos195.Mast

import Erdos195.GaleSelect

/-! # Many short steps at a single time cut -/

namespace Erdos195.Gale
open Erdos195.Squall Finset

/-- All mesh sizes in (D,2D] are tested with rows of equal lane length m. -/
structure Band (X k B D m : ℕ) : Prop where
  pos : 0 < D
  width : ∃ j ≤ k, m = 2^j
  lower : B*X ≤ D*m*m
  upper : 8*B*(D*m) ≤ X
  room : 4*(guard k+2)*(D*m) ≤ X

def Within (p : Ranking) (X T D H : ℕ) (b : Tile) :=
  Shot p X T 1 H b ∧ D < b.2

open scoped Classical in
noncomputable def pile (p : Ranking) (X T D H : ℕ) (E : Finset ℕ) :=
  ((Icc X (10*X)) ×ˢ Icc 1 (10*X)).filter fun a =>
    Within p X T D H a ∧ Disjoint (sites a) E

variable {p : Ranking} {X T k R D m d B s H n : ℕ} {a : Tile} {E W : Finset ℕ}

theorem mem_pile : a ∈ pile p X T D H E ↔ Within p X T D H a ∧ Disjoint (sites a) E := by
  classical
  rw [pile,mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨⟨⟨ha,hb,hc,_⟩,_⟩,_⟩
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha,by omega⟩,mem_Icc.mpr ⟨hc,by omega⟩⟩

theorem pile.bounded (p : Ranking) (k T D H : ℕ) (E : Finset ℕ) :
    Bounded (pile p (2^k) T D H E) (k+4) := by
  intro a ha
  obtain ⟨_,hh,pos,_⟩ := (mem_pile.mp ha).1.1
  rw [pow_add,show (2:ℕ)^4=16 by decide]
  exact ⟨pos,by omega⟩

theorem Band.mesh (q : Band X k B D m) (lo : D < d) (hi : d ≤ 2*D) :
    Mesh X k B d (d*m) := by
  obtain ⟨j,hj,h⟩ := q.width
  refine ⟨by omega,⟨j,hj,by rw [h]⟩,?_,?_,?_⟩
  · have hh := Nat.mul_le_mul_right d (q.lower.trans
      (Nat.mul_le_mul_right m (Nat.mul_le_mul_right m lo.le)))
    linarith
  · have hh := Nat.mul_le_mul_left (4*B) (Nat.mul_le_mul_right m hi)
    linarith only [hh,q.upper]
  · have hh := Nat.mul_le_mul_left (2*(guard k+2)) (Nat.mul_le_mul_right m hi)
    linarith only [hh,q.room]

theorem Dip.serves (h : Dip p T X B) (hp : Function.Injective p)
    (h4 : Span.Protected p X) (hb : 0 < B) (q : Band X k B D m)
    (hh : 2*(guard k+1)*(D*m) ≤ H) (he : B*k*(2*guard k+2)*(E.card+3*s) ≤ 120*(D*m)) :
    Serves (pile p X T D H E) D s := by
  constructor
  intro d lo hi
  obtain ⟨S,hs,c⟩ := h.packing hp h4 hb (q.mesh lo hi)
    (he.trans (Nat.mul_le_mul_left 120 (Nat.mul_le_mul_right m lo.le)))
  refine ⟨S,?_,by omega,c.separate,fun a ha => (c.valid a ha).2.2.2.2.1⟩
  intro a ha
  obtain ⟨hx,hz,ht,hu,dv,v⟩ := c.valid a ha
  refine mem_pile.mpr ⟨⟨⟨hx,hz,ht,?_,one_dvd _,v⟩,lo.trans_le (Nat.le_of_dvd ht dv)⟩,
    c.clear a ha⟩
  have := Nat.mul_le_mul_left (guard k+1) (Nat.mul_le_mul_right m hi)
  linarith only [hu,hh,this]

theorem Dip.volume (h : Dip p T (2^k) B) (hp : Function.Injective p)
    (h4 : Span.Protected p (↑(2^k:ℕ))) (hb : 0 < B) (q : Band (2^k) k B D m)
    (hh : 2*(guard k+1)*(D*m) ≤ H) (he : B*k*(2*guard k+2)*(E.card+3*s) ≤ 120*(D*m)) :
    D*(s+1) ≤ (k+4)*#(pile p (2^k) T D H E) :=
  (h.serves hp h4 hb q hh he).volume (pile.bounded p k T D H E) q.pos

theorem Dip.rainbow (h : Dip p T (2^k) B) (hp : Function.Injective p)
    (h4 : Span.Protected p (↑(2^k:ℕ))) (hb : 0 < B) (q : Band (2^k) k B D m)
    (hh : 2*(guard k+1)*(D*m) ≤ H)
    (he : B*k*(2*guard k+2)*(E.card+3*(3*n)) ≤ 120*(D*m))
    (hw : (k+4)*(W.card+n) < D) :
    ∃ S : Finset Tile, S.card=n+1 ∧
      Pack S E (fun a => Within p (2^k) T D H a ∧ a.2 ∉ W) ∧
      Set.InjOn Prod.snd (S : Set Tile) := by
  obtain ⟨S,hs,c,b⟩ := (h.serves hp h4 hb q hh he).rainbow (pile.bounded p k T D H E) q.pos
    (F := ∅) (by simp) hw
  have f (i) (hi : i ∈ S) := mem_pile.mp (c.valid i hi).1
  exact ⟨S,hs,⟨fun i hi => ⟨(f i hi).1,(c.valid i hi).2⟩,fun i hi => (f i hi).2,c.separate⟩,b⟩

end Erdos195.Gale

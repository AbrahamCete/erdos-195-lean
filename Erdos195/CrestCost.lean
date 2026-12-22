import Erdos195.CrestPrice

/-! # Paying simultaneously for many disjoint crossings at every mesh -/

namespace Erdos195.Crest
open Erdos195.Gale Erdos195.Squall Finset

variable {p : Ranking} {T X B D d j M L b k : ℕ} {E : Finset ℕ}

theorem cost (hu : 2^j = 2^44*B*L) (hl : j+1 ≤ 2*L)
    (hd : d ≤ 2*(M*L)) (he : E.card ≤ M) :
    2^39*B*(d*(j+1)+j^2*(E.card+3*M)) ≤ 2^j*(M*L) := by
  rw [hu]
  calc
    _ ≤ 2^39*B*((2*(M*L))*(2*L)+(2*L)^2*(M+3*M)) := by gcongr;omega
    _ = 20*(2^39*B)*L*(M*L) := by ring
    _ ≤ _ := by
      rw [←mul_assoc 20]
      gcongr
      decide

theorem service (h : Dip p T X B) (hp : Function.Injective p)
    (h4 : Span.Protected p X) (hx : 0 < X) (hb : 0 < B)
    (hu : 2^j = 2^44*B*L) (hl : j+1 ≤ 2*L)
    (hv : X=2^j*(M*L)) (he : E.card ≤ M) :
    Store (pile p X T (M*L) (X/4) E) (M*L) (2^j) M := by
  refine ⟨?_,?_⟩
  · have eq : X = (4194304*B*L*(M*L))*4194304 := by rw [hv,hu];ring
    constructor
    intro d lo hi
    have hw : 4194304*B*L*(M*L) ≤ d*2^j := by
      have hh := Nat.mul_le_mul_right (2^j) lo.le
      linarith only [hh,hv,eq]
    obtain ⟨S,hs,c⟩ := pack_at h hp h4 hx hb eq (by omega : 0 < d)
      hw ((cost hu hl hi he).trans_eq hv.symm)
    refine ⟨S,?_,by omega,c.separate,fun a ha => (c.valid a ha).2.2.2.2.1⟩
    intro a ha
    obtain ⟨hs,hz,ht,hu',dv,v⟩ := c.valid a ha
    exact mem_pile.mpr ⟨⟨⟨hs,hz,ht,hu',one_dvd _,v⟩,
      lo.trans_le (Nat.le_of_dvd ht dv)⟩,c.clear a ha⟩
  · intro a ha
    obtain ⟨_,_,ht,hh,_⟩ := (mem_pile.mp ha).1.1
    exact ⟨ht,by omega⟩

theorem Ready.store (r : Ready k b) (h : Dip p T (2^k) (2^b))
    (hp : Function.Injective p) (h4 : Span.Protected p (↑(2^k:ℕ)))
    (he : E.card ≤ 256*width k b) :
    Store (pile p (2^k) T (mesh k b) (2^k/4) E) (mesh k b) (2^scale b) (256*width k b) :=
  service h hp h4 (by positivity) (by positivity) (scale_eq b) (resolution b) r.split he

end Erdos195.Crest

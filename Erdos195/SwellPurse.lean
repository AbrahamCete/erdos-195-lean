import Erdos195.SwellTime
import Erdos195.SwellChord
import Erdos195.RillWell
import Erdos195.ChordBand

/-! # The short, local comparison service at one row size

A strip in the argument below belongs to the rescaled lattice where a
single lane has width one. The long comparisons used here are all linear
in the strip width. No access at larger distances is assumed.
-/

namespace Erdos195.Swell
open Erdos195.Span Flare

def stamp (p : Ranking) : Clock := fun x => p x

structure Purse (p : Ranking) (m : ℤ) : Prop where
  inj : Function.Injective p
  free : FourFree p
  big : 8*Q ≤ m
  long : ∀ {a q : ℤ}, -2^24*m ≤ a → Dy q → q ≤ 4*Q →
    Access (lane p a q) (-100) 0 (16*start*m)

namespace Purse
variable {p : Ranking} {m n t : ℤ} (w : Purse p m)
include w

theorem pos : 0 < m := lt_of_lt_of_le (by decide) w.big

theorem arch (hw : Dy m) (hn : 0 ≤ n) : Arch (stamp p) m n (Regular (stamp p) m) where
  width := hw
  len := hn
  inj := fun _ _ he => w.inj (Int.ofNat_inj.mp he)
  free := by
    intro a b c e _ _ _ _ h₁ h₂ h₃ h₄ h₅
    have := w.free a b
    rw [show 2*b-a=c by omega,show 3*b-2*a=e by omega] at this
    exact this (Int.ofNat_lt.mp h₃) (Int.ofNat_lt.mp h₄) (Int.ofNat_lt.mp h₅)
  glide := by
    intro d x y u v i h hg hl hh hd hb hx hy hu hv _ _ hx' hy' he ht
    have room {x : ℤ} (hx : Close m n h x) : Room m i x := by
      have := hx.2
      unfold Room;omega
    exact hg hd.dy (hb.trans (by decide)) (room hx) (room hy) (room hu)
      (room hv) hx' hy' he ht

theorem base : Access p (-100) 0 (16*start*m) := by
  have hh : lane p 0 1 = p := by ext x;simp [lane]
  rw [← hh]
  exact w.long (a := 0) (q := 1) (by linarith [w.pos]) ⟨0,rfl⟩ (by decide)

/-- Empty followed by full already costs an arbitrarily large fixed number
of transitions, well above the number of discarded rows in the sprint. -/
theorem slow (hn : 0 ≤ n) (ho : Off (stamp p) m 0 t) (he : On (stamp p) m n t) :
    start ≤ n := by
  have hh := w.base
  have hm : 8 ≤ m := (show (8:ℤ) ≤ 8*Q by decide).trans w.big
  have late (x : ℤ) (hx : 0 ≤ x) (hb : x < m) : t ≤ p x := by
    have hr := mem_row.mpr (show 0 ≤ x ∧ x < m from ⟨hx,hb⟩)
    have ht := (mem_new (p := stamp p) (i := 0) (t := t) hr).mp (by rw [ho];simp)
    simpa [stamp] using ht
  have soon (z : ℤ) (hz : 0 ≤ z) (hb : z < m) : (p (n*m+z):ℤ) < t :=
    (mem_early.mp (show z ∈ early (stamp p) m n t by rw [he];exact mem_row.mpr ⟨hz,hb⟩)).2
  obtain ⟨x,hx,hb,hr⟩ : ∃ x : ℤ, 0 ≤ x ∧ x ≤ 1 ∧ Rise p x := by
    rcases hh.either (x := 0) (by decide) with hr|hr
    · exact ⟨0,le_rfl,by decide,hr⟩
    exact ⟨1,by decide,le_rfl,hr⟩
  have hw := mul_nonneg hn w.pos.le
  let z := (x+1-n*m)%2
  have hz : 0 ≤ z ∧ z ≤ 1 := by unfold z;omega
  have hp : x%2 ≠ (n*m+z)%2 := by unfold z;omega
  have ht := (hh.band.patch (n*m+z) (by omega)).either (a := n*m+z) (by omega)
    (by decide : (0:ℤ) < 2) (by omega)
  obtain ⟨y,hy,hu,hq,hl⟩ : ∃ y : ℤ, 2 ≤ y ∧ y ≤ 5 ∧ x%2 ≠ (n*m+y)%2 ∧
      p (n*m+y-2) < p (n*m+y) := by
    rcases ht with h|h
    · refine ⟨z+2,by omega,by omega,by omega,?_⟩
      rw [←add_assoc,add_sub_cancel_right];exact h
    · refine ⟨z+4,by omega,by omega,by omega,?_⟩
      rw [show n*m+(z+4)-2=n*m+z+2 by omega,←add_assoc];exact h
  by_contra! h
  have hD : n*m+y-x ≤ 16*start*m := by
    have := mul_le_mul_of_nonneg_right h.le w.pos.le
    norm_num [start] at this ⊢
    omega
  have := hh.arrive (by omega) (by omega) hD hq (by decide : (0:ℤ)<2) (by decide)
    (by decide) hr hl
  have := soon y (by omega) (by omega)
  have := late x hx (by omega)
  omega

end Purse

end Erdos195.Swell

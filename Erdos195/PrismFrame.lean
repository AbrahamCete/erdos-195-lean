import Erdos195.PrismClock

/-! # A local coordinate criterion for respecting infinitely many prescribed cuts -/

namespace Erdos195.Prism
open Mantissa

structure Frame where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  ab : a ≠ b
  third : c = 2*b-a
  fourth : d = 3*b-2*a

namespace Frame
variable (w : Frame)

def Marked (S : Set ℤ) := w.a ∈ S ∧ w.b ∈ S ∧ w.c ∈ S ∧ w.d ∈ S

def Inside (R : ℕ) :=
  mag w.a < R ∧ mag w.b < R ∧ mag w.c < R ∧ mag w.d < R

def Posted (p : Ranking) := p w.a < p w.b ∧ p w.b < p w.c ∧ p w.c < p w.d

def Linear (v : ℤ → ℤ) :=
  v w.c = 2*v w.b-v w.a ∧ v w.d = 3*v w.b-2*v w.a

theorem next {R U : ℕ} (h : 5 * R ≤ U) (ha : mag w.a < R) (hb : mag w.b < R) :
    w.Inside U := by
  simp only [Inside, mag_lt] at *
  have := w.third
  have := w.fourth
  omega

end Frame

def Excludes (F : Frame → Prop) (p : Ranking) : Prop :=
  ∀ w : Frame, F w → ¬ w.Posted p

def Avoids (S : Set ℤ) := Excludes (fun w => w.Marked S)

/-- An arithmetic coordinate at a single change of scale. Its linearity
is needed only on the samples up to the end of one further layer. -/
structure Chart (F : Frame → Prop) (R U V : ℕ) where
  plot : ℤ → ℤ
  old : ∀ x, mag x < R → plot x = 0
  fresh : ∀ x, plot x = 0 → mag x < U
  preserves : ∀ w : Frame, F w → w.Inside V → w.Linear plot

namespace Ladder
variable {L : Ladder} {F : Frame → Prop}

abbrev Atlas (L : Ladder) (F : Frame → Prop) :=
  ∀ i, Chart F (L.R i) (L.R (i+1)) (L.R (i+2))

def row (P : L.Atlas F) : ℕ → Line
  | 0 => Line.bits
  | i + 1 => (row P i).lift (P i).plot

variable (P : L.Atlas F) (w : Frame)

theorem alternate (hs : F w) (i : ℕ) (hin : w.Inside (L.R (i+1))) :
    (row P i).Alternates w.a w.b w.c w.d := by
  induction i with
  | zero => exact Line.alternate w.ab w.third w.fourth
  | succ i ih =>
    obtain ⟨hc,hd⟩ := (P i).preserves w hs hin
    apply (row P i).step w.ab w.third w.fourth hc hd
    intro ha hb hC hD
    exact ih ⟨(P i).fresh _ ha, (P i).fresh _ hb,
      (P i).fresh _ hC, (P i).fresh _ hD⟩

/-- If the last point has left the current layer, an earlier first
point still precedes the second in the current auxiliary order. -/
theorem enter (hs : F w) (i : ℕ) (ha : L.slot w.a < i)
    (hin : w.Inside (L.R (i+1))) (hd : i < L.slot w.d) :
    (row P i).lt w.a w.b := by
  cases i with
  | zero => omega
  | succ i =>
    have h₀ := (P i).old _ ((L.slot_le _ _).mp (Nat.le_of_lt_succ ha))
    apply (row P i).first h₀
    intro h
    obtain ⟨_, hh⟩ := (P i).preserves w hs hin
    have hu := (P i).fresh w.d (by omega)
    exact not_le.mpr hd ((L.slot_le _ _).mpr hu)

theorem reversed (hs : F w) (i : ℕ) (ha : mag w.a < L.R i)
    (hb : mag w.b < L.R i) (h : (row P (i+1)).lt w.c w.d) :
    (row P i).lt w.d w.c := by
  have hu := (L.gap i).trans (L.mono (show i + 1 ≤ i + 2 by omega))
  obtain ⟨hc,hd⟩ := (P i).preserves w hs (w.next hu ha hb)
  have := (P i).old _ ha
  have := (P i).old _ hb
  exact ((row P i).zero (v := (P i).plot) (a := w.c) (b := w.d)
    (by omega) (by omega)).mp h

end Ladder
end Erdos195.Prism

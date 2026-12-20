import Erdos195.BeaconScreen
import Erdos195.ShortPrice

/-!
# Accounting for turns at all dyadic splits of one interval

A board remembers just a clock and the allowed *starts* of triples.
Passing to either child also changes the two ends of the interval.
The counter below is the actual number of (start, mesh) pairs;
in particular a mesh is not charged twice for lying on an ancestor.
-/

namespace Erdos195.Tide

open Beacon Chord Finset

structure Board where
  p : Ranking
  lo : ℤ
  hi : ℤ

namespace Board

def down (w : Board) (r : ℤ) : Board :=
  ⟨child w.p r, (w.lo+1-r)/2, (w.hi-r)/2⟩

theorem band (w : Board) (r x : ℤ) :
    Band (w.down r).lo (w.down r).hi x ↔ Band w.lo w.hi (2*x+r) := by
  simp only [Band,down]
  omega

/-- No increasing four-term progression entirely on this board.
Convexity makes it sufficient to check membership of the two ends. -/
def Sealed (w : Board) := ∀ a b, Band w.lo w.hi a → Band w.lo w.hi (3*b-2*a) →
  w.p a < w.p b → w.p b < w.p (2*b-a) → w.p (2*b-a) < w.p (3*b-2*a) → False

theorem Sealed.down {w : Board} (hs : w.Sealed) (r : ℤ) : (w.down r).Sealed := by
  intro a b ha hb
  have h₁ := (w.band _ _).mp ha
  have h₂ := (w.band _ _).mp hb
  rw [show 2*(3*b-2*a)+r = 3*(2*b+r)-2*(2*a+r) by ring] at h₂
  have hh := hs _ _ h₁ h₂
  rw [show 2*(2*b+r)-(2*a+r) = 2*(2*b-a)+r by ring,
      show 3*(2*b+r)-2*(2*a+r) = 2*(3*b-2*a)+r by ring] at hh
  exact hh

theorem Sealed.guard {w : Board} (hs : w.Sealed) {L U D : ℤ}
    (hl : w.lo ≤ L) (hu : U ≤ w.hi) : Guard w.p L U D := by
  rintro b y x a d z ⟨hb,hb'⟩ _ _ ⟨ha,ha'⟩ _ _ _ _ eb ea
  have h := hs b y ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
  rw [show 2*y-b=x by omega,show 3*y-2*b=a by omega] at h
  exact h

noncomputable def starts (w : Board) (d : ℤ) : Finset ℤ := by
  classical
  exact {x ∈ Icc w.lo w.hi | Turn w.p d x}

theorem mem (w : Board) (d x : ℤ) :
    x ∈ w.starts d ↔ Band w.lo w.hi x ∧ Turn w.p d x := by
  classical
  simp [starts,Band]

theorem split (w : Board) (d : ℤ) :
    (w.starts (2*d)).card =
      ((w.down 0).starts d).card + ((w.down 1).starts d).card := by
  classical
  have count (r : ℤ) (hr : 0 ≤ r ∧ r < 2) :
      ((w.down r).starts d).card =
      ((w.starts (2*d)).filter fun x => x%2 = r).card := by
    refine card_bij (fun i _ => 2*i+r) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hx,ht⟩ := (mem _ _ _).mp hi
      refine mem_filter.mpr ⟨(mem _ _ _).mpr ⟨(w.band _ _).mp hx,?_⟩,by omega⟩
      change Turn (child w.p r) d i at ht
      unfold Turn Fast child at ht
      rw [show 2*(i+d)+r=2*i+r+2*d by ring,
        show 2*(i+d+d)+r=2*i+r+2*d+2*d by ring] at ht
      exact ht
    · intro i _ j _ e; omega
    · intro x hx
      obtain ⟨ht,he⟩ := mem_filter.mp hx
      have hh : x = 2*(x/2)+r := by omega
      refine ⟨x/2,(mem _ _ _).mpr ?_,hh.symm⟩
      obtain ⟨hb,hf⟩ := (mem _ _ _).mp ht
      rw [hh] at hb hf
      exact ⟨(w.band _ _).mpr hb,hf.pull⟩
  rw [count 0 (by decide), count 1 (by decide)]
  have he : ((w.starts (2*d)).filter fun x => x%2=1) =
      (w.starts (2*d)).filter fun x => ¬x%2=0 := by
    ext x; simp only [mem_filter]; exact and_congr_right (fun _ => by omega)
  rw [he,card_filter_add_card_filter_not]

noncomputable def total (w : Board) (n : ℕ) :=
  ∑ j ∈ range n, (w.starts (2^j)).card

theorem total_step (w : Board) (n : ℕ) :
    w.total (n+1) = (w.starts 1).card + (w.down 0).total n + (w.down 1).total n := by
  unfold total
  simp only [sum_range_succ',pow_succ',pow_zero,split,sum_add_distrib]
  omega

/-- Two credits per local turn; only half the children's combined credit
survives a level. The discarded part pays for branching among losses. -/
noncomputable def credit (w : Board) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*(w.starts 1).card +
      ((w.down 0).credit n + (w.down 1).credit n)/2

theorem cap (w : Board) (n : ℕ) : w.credit n ≤ 2*w.total n := by
  induction n generalizing w with
  | zero => simp [credit,total]
  | succ n ih =>
    rw [credit,total_step]
    have := ih (w.down 0)
    have := ih (w.down 1)
    omega

theorem left (w : Board) (n : ℕ) (r : ℤ) (h : 0 ≤ r ∧ r < 2) :
    (w.down r).credit n + 1 ≤ 2*(w.credit (n+1)+1) := by
  rw [credit]
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> omega

theorem two_mesh (w : Board) (n : ℕ) :
    (w.starts 2).card ≤ w.credit (n+2) := by
  rw [show (2:ℤ)=2*1 by decide,w.split,credit,credit,credit]
  omega

theorem four_mesh (w : Board) (n : ℕ) :
    (w.starts 4).card ≤ 2*w.credit (n+3)+1 := by
  have := (w.down 0).two_mesh n
  have := (w.down 1).two_mesh n
  rw [show (4:ℤ)=2*2 by decide,w.split,credit]
  omega

theorem flat {w : Board} {n : ℕ} (h : w.credit (n+2) = 0) :
    Flat w.p w.lo w.hi 2 := by
  have hh := w.two_mesh n
  rw [credit] at h hh
  apply flat_of
  · intro x hx ht
    have : 0 < (w.starts 1).card := card_pos.mpr ⟨x,(mem _ _ _).mpr ⟨hx,ht⟩⟩
    omega
  · intro x hx ht
    have : 0 < (w.starts 2).card := card_pos.mpr ⟨x,(mem _ _ _).mpr ⟨hx,ht⟩⟩
    omega

end Board
end Erdos195.Tide

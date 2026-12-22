import Erdos195.SurgeRay
import Erdos195.SurgeTips

/-! # A synchronized alternative for arbitrary internally clean rays -/

namespace Erdos195.Surge
open RayMerge Beacon Chord

variable {A B : Ray} {k r s : ℕ} {j : ℤ} {p : Ranking}

def cell (A : Ray) (k r : ℕ) (x : ℕ) := A (2^k*x+r)

structure Slot (A : Ray) (k r : ℕ) (j : ℤ) : Prop where
  phase : ∃ T : ℕ, ∀ x ≥ T, cell A k r x < cell A k r (x+1) ↔ (x:ℤ)%2 = j
  steep : ∀ D : ℕ, ∃ T : ℕ, ∀ x ≥ T, cell A k r x ≤ D*x → (x:ℤ)%2 = j

/-- The matching right and left cells represent the same raw integer
residue. Their local indices are in opposite spatial directions. -/
def Locked (A B : Ray) :=
  ∀ k r s : ℕ, r+s+1 = 2^k →
    ∃ j : ℤ, 0 ≤ j ∧ j < 2 ∧ Slot A k r j ∧ Slot B k s j

theorem read (A : Ray) (k r x : ℕ) :
    zoom (clock A) k r x = 2*cell A k r x := by
  unfold zoom cell
  rw [← clock_eq]
  push_cast
  rfl

theorem slot (ha : Function.Injective A) (h : AtNodes Cadence (clock A))
    (hf : Phase (zoom (clock A) k r) j) : Slot A k r j := by
  have hp := zoom_inj (clock_inj ha) k r
  have hs := (sweep hp (restrict h k r) hf).steep hp
  obtain ⟨S,hS⟩ := hf.eventual
  constructor
  · refine ⟨S.toNat,fun x hx => ?_⟩
    have := hS x (by omega)
    rw [Fast,read,show (x:ℤ)+1=↑(x+1:ℕ) by omega,read] at this
    omega
  · intro D
    obtain ⟨T,ht⟩ := hs (2*D)
    refine ⟨T.toNat,fun x hx hc => ht x (by omega) ?_⟩
    rw [read]
    exact_mod_cast (show 2*cell A k r x ≤ 2*D*x by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hc)

/-- The last spatial record in a cell, when high, lies in the same slot.
This implication has no density or time-growth premise. -/
theorem Slot.records (h : Slot A k r j) :
    ∃ T : ℕ, ∀ x ≥ T, (∀ y > x, cell A k r x < cell A k r y) → (x:ℤ)%2 = j := by
  obtain ⟨T,ht⟩ := h.phase
  exact ⟨T,fun x hx he => (ht x hx).mp (he _ (by omega))⟩

private theorem right_phase (ht : Same A (right p)) (h : Slot A k r j)
    (hj : 0 ≤ j ∧ j < 2) : Phase (zoom p k r) j := by
  obtain ⟨T,hT⟩ := h.phase
  refine ⟨hj,T,fun x hx => ?_⟩
  have he := hT x.toNat (by omega)
  unfold cell at he
  rw [ht] at he
  unfold right at he
  push_cast at he
  rwa [Int.toNat_of_nonneg (by omega : 0 ≤ x)] at he

private theorem left_phase (ht : Same B (left p)) (h : Slot B k s j)
    (hj : 0 ≤ j ∧ j < 2) (hs : r+s+1 = 2^k) :
    Phase (rev (zoom p k r)) (1-j) := by
  obtain ⟨T,hT⟩ := h.phase
  refine ⟨⟨by omega,by omega⟩,(T:ℤ)+1,fun x hx => ?_⟩
  have he := hT (x-1).toNat (by omega)
  unfold cell at he
  rw [ht] at he
  unfold left at he
  push_cast at he
  have hs' : (r:ℤ)+s+1 = 2^k := by exact_mod_cast hs
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ x-1),
    show -1-(2^k*(x-1)+s) = 2^k*(-x)+r by linarith,
    show -1-(2^k*(x-1+1)+s) = 2^k*(-(x+1))+r by linarith] at he
  unfold Fast rev zoom
  omega

theorem lock (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : RayMerge.Clean A) (cb : RayMerge.Clean B) (nc : NoCross A B)
    (ea : Calm (clock A)) (eb : Calm (clock B)) : Locked A B := by
  obtain ⟨p,hp,h4,ht⟩ := (merge_iff ha hb).mpr ⟨ca,cb,nc⟩
  obtain ⟨pa,pb⟩ := tracks ht ea eb
  have hc := compass hp h4 pa pb
  have wa := ea.ray (clock_inj ha) (clock_free ca)
  have wb := eb.ray (clock_inj hb) (clock_free cb)
  intro k r s hs
  obtain ⟨i,hi⟩ := (wa k r).phase
  obtain ⟨j,hj⟩ := (wb k s).phase
  have a := slot ha wa (k := k) (r := r) hi
  have b := slot hb wb (k := k) (r := s) hj
  have he := right_phase ht.1 a hi.bit
  have hf := left_phase ht.2 b hj.bit hs
  have ne : i ≠ 1-j := fun e => (subcompass hc k r).opposed he (e.symm ▸ hf)
  have := hi.bit
  have := hj.bit
  rw [show j=i by omega] at b
  exact ⟨i,hi.bit.1,hi.bit.2,a,b⟩

/-- No prescribed priority, growth condition or time synchronization. -/
theorem pair (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : RayMerge.Clean A) (cb : RayMerge.Clean B) (nc : NoCross A B) :
    RayStorm A ∨ RayStorm B ∨ Locked A B := by
  rcases calm_or_storm (clock_inj ha) with ea|e
  · rcases calm_or_storm (clock_inj hb) with eb|e
    · exact .inr (.inr (lock ha hb ca cb nc ea eb))
    · exact .inr (.inl e)
  · exact .inl e

/-- The obstruction uses the *given* internal ranks, not a surrogate merge. -/
theorem rectangle (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : RayMerge.Clean A) (cb : RayMerge.Clean B) (ea : ¬RayStorm A) (eb : ¬RayStorm B)
    (f : ¬Locked A B) :
    ∃ x x' y y', A x ≤ A x' ∧ B y ≤ B y' ∧ Ahead A B x' y ∧ Ahead B A y' x := by
  by_contra! h
  have nc : NoCross A B := h
  exact f (((pair ha hb ca cb nc).resolve_left ea).resolve_left eb)

end Erdos195.Surge

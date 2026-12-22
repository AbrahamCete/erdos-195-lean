import Erdos195.SurgeTone
import Erdos195.BeaconLine

/-!
# From discounted logarithms to two opposite comparison laws

The open alternatives will be stated in terms of packets, not of chosen
preferences. All comparison laws below are *deduced* from the absence
of such packets in an arbitrary four-free order.
-/

namespace Erdos195.Surge
open Beacon Chord

variable {p : Ranking}

def Calm (p : Ranking) := AtNodes Quiet p

/-- Composition allows arbitrary fixed shifts, including negative shifts. -/
theorem restrict {P : Ranking → Prop} (h : AtNodes P p) (k : ℕ) (r : ℤ) :
    AtNodes P (zoom p k r) := by
  intro l t
  rw [show zoom (zoom p k r) l t = zoom p (k+l) (2^k*t+r) by
    funext x; unfold zoom; congr 1; rw [pow_add]; ring]
  exact h _ _

theorem affine_free (h4 : FourFree p) (k : ℕ) (r : ℤ) :
    FourFree (zoom p k r) := by
  intro a b hab
  have hh := h4 (2^k*a+r) (2^k*b+r) hab
  rw [show 2*(2^k*b+r)-(2^k*a+r)=2^k*(2*b-a)+r by ring,
      show 3*(2^k*b+r)-2*(2^k*a+r)=2^k*(3*b-2*a)+r by ring] at hh
  exact hh

theorem reverse_free (h4 : FourFree p) : FourFree (rev p) := by
  intro a b hab
  have hh := h4 (-a) (-b) hab
  rw [show 2*(-b)- -a = -(2*b-a) by omega,
      show 3*(-b)-2*(-a) = -(3*b-2*a) by omega] at hh
  exact hh

theorem Calm.rhythm (h : Calm p) (hp : Function.Injective p) (h4 : TailFree p) :
    Cadence p := by
  refine ⟨margin,by decide,fun n => ?_⟩
  induction n with
  | zero =>
    obtain ⟨T,ht⟩ := tone h hp h4 0
    exact ⟨T,fun i hi => by rwa [show i=0 by omega]⟩
  | succ n ih =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨B,hB⟩ := tone h hp h4 (n+1)
    refine ⟨max A B,fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl|ht
    · exact hB.weaken (le_max_right _ _)
    · exact (hA i (by omega)).weaken (le_max_left _ _)

theorem Calm.all (h : Calm p) (hp : Function.Injective p) (h4 : FourFree p) :
    AtNodes Cadence p := by
  intro k r
  exact Calm.rhythm (restrict h k r) (zoom_inj hp _ _) (global_tail (affine_free h4 k r))

theorem compass (hp : Function.Injective p) (h4 : FourFree p)
    (h : Calm p) (g : Calm (rev p)) : Compass p :=
  ⟨hp,h4,h.all hp h4,g.all (rev_inj hp) (reverse_free h4)⟩

theorem subcompass (h : Compass p) (k : ℕ) (r : ℤ) : Compass (zoom p k r) := by
  refine ⟨zoom_inj h.inj _ _,affine_free h.free _ _,restrict h.east k r,?_⟩
  rw [show rev (zoom p k r) = zoom (rev p) k (-r) by
    funext x; change p (2^k*(-x)+r) = p (-(2^k*x + -r)); congr 1; ring]
  exact restrict h.west k (-r)

/-- There is a whole fixed residue modulo 4 beating every sufficiently
distant point of the opposite parity, at *any* fixed distance ratio. -/
def Sweep (p : Ranking) (j : ℤ) :=
  ∃ r : ℤ, 0 ≤ r ∧ r < 4 ∧ r%2 = j ∧ ∀ D : ℤ, 1 ≤ D →
    ∃ B : ℤ, 1 ≤ B ∧ ∀ x y : ℤ, B ≤ x → B ≤ y → |y-x| ≤ D*min x y →
      x%4 = r → y%2 ≠ j → p x < p y

theorem sweep (hp : Function.Injective p) (h : AtNodes Cadence p)
    {j : ℤ} (hj : Phase p j) : Sweep p j := by
  obtain ⟨k,hk⟩ := (h.descend j).root.phase
  have := hj.bit
  have := hk.bit
  obtain ⟨Q,hq⟩ := hj.eventual
  obtain ⟨S,hs⟩ := hk.second
  refine ⟨2*k+j,by omega,by omega,by omega,fun D hd => ?_⟩
  obtain ⟨B,hb,hr⟩ := h.root.long hp D hd
  refine ⟨max B (max Q S),by omega,fun x y hx hy hg hr' he => ?_⟩
  apply hr x y (by omega) (by omega) hg (by omega) ((hq x (by omega)).mpr (by omega))
  exact .inl ((hs x (by omega) (by omega)).mpr (by omega))

theorem phases (h : Compass p) :
    ∃ j : ℤ, Phase p j ∧ Phase (rev p) (1-j) ∧ Sweep p j ∧ Sweep (rev p) (1-j) := by
  obtain ⟨j,hj⟩ := h.phase
  obtain ⟨k,hk⟩ := h.rev.phase
  have he : j ≠ k := fun he => h.opposed hj (he.symm ▸ hk)
  have := hj.bit
  have := hk.bit
  rw [show k=1-j by omega] at hk
  exact ⟨j,hj,hk,sweep h.inj h.east hj,sweep h.rev.inj h.west hk⟩

end Erdos195.Surge

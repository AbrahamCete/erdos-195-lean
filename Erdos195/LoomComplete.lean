import Erdos195.LoomWindow
import Erdos195.LoomPulse
import Erdos195.RayMerge

/-!
# An exact, node-dependent streaming formulation of Erdős 195

The difference from a bound on a particular scheduling algorithm is
the converse. Every solution induces a machine satisfying all tests;
the two children need not have the same order, lead, or choice of seed.
-/

namespace Erdos195.Loom

/-- Only used to prove completeness. No state in this type is presumed. -/
structure Row where
  p : Ranking
  one : Function.Injective p
  onto : Function.Surjective p
  free : FourFree p

namespace Row

noncomputable section

def pulse (a : Row) (j x : ℤ) := a.p (j-2*x)

theorem onePulse (a : Row) (j : ℤ) : Function.Injective (a.pulse j) := by
  intro x y g
  have v : j-2*x = j-2*y := a.one g
  omega

def stream (a : Row) (j : ℤ) : ℕ ≃ ℤ :=
  (enumerate_ranking _ (a.onePulse j)).choose

theorem ordered (a : Row) (j : ℤ) : StrictMono (fun n => a.pulse j (a.stream j n)) :=
  fun _ _ h => (enumerate_ranking _ (a.onePulse j)).choose_spec h

theorem transport (a : Row) (j : ℤ) {x y : ℤ}
    (h : (a.stream j).symm x < (a.stream j).symm y) :
    a.p (j-2*x) < a.p (j-2*y) := by
  have := a.ordered j h
  simpa only [Equiv.apply_symm_apply, pulse] using this

def next (a : Row) (j : ℤ) : Row where
  p := (a.stream j).symm
  one := (a.stream j).symm.injective
  onto := (a.stream j).symm.surjective
  free := by
    intro x y h g e
    have u := a.transport j h
    have v := a.transport j g
    have w := a.transport j e
    rw [show j-2*(2*y-x) = 2*(j-2*y)-(j-2*x) by omega] at v w
    rw [show j-2*(3*y-2*x) = 3*(j-2*y)-2*(j-2*x) by omega] at w
    exact a.free _ _ u v w

def system : Machine Row where
  go := next
  slot a j n := a.pulse j (a.stream j n)
  seed a := a.p 0
  keep a := by
    change a.pulse 0 (a.stream 0 ((a.stream 0).symm 0)) = a.p 0
    simp [pulse]
  strict a _ _ := a.ordered _
  separate a := by
    intro i j hi hj g x y e
    have h : i-2*a.stream i x = j-2*a.stream j y := a.one e
    unfold Bit at *
    omega

theorem exact_rank (a : Row) (x : ℤ) : system.rank a x = a.p x := by
  induction x using WellFounded.induction (measure weight).wf generalizing a with
  | h x ih =>
    by_cases g : x = 0
    · subst x
      exact system.zero _
    rw [system.unfold_rank, ih (tail x) (falls g)]
    change a.pulse (x%2) (a.stream (x%2) ((a.stream (x%2)).symm (tail x))) = a.p x
    rw [Equiv.apply_symm_apply, pulse, recover]

theorem exact_clock (a : Row) : system.rank a = a.p := funext (a.exact_rank)

end
end Row

def Live {ι : Type} (s : Machine ι) : Prop :=
  s.Full ∧ (∀ a, s.Start a) ∧ WellFounded s.Link

theorem realize {ι : Type} (s : Machine ι) (h : Live s) (c : ∀ a, s.Clear a)
    (a : ι) : ∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4 := by
  have b : Function.Bijective (s.rank a) := ⟨s.injective a,(s.onto_iff.mpr h) a⟩
  let f := (Equiv.ofBijective _ b).symm
  exact ⟨f,(fourFree_iff f).mp (s.free_of_clear c a)⟩

theorem complete (h : ∃ p : Ranking, Function.Injective p ∧ FourFree p) :
    ∃ (ι : Type) (_ : ι) (s : Machine ι), Live s ∧ ∀ a, s.Clear a := by
  obtain ⟨p,i,e⟩ := h
  obtain ⟨f,g⟩ := counterexample_of_rank i e
  refine ⟨Row,⟨f.symm,f.symm.injective,f.symm.surjective,(fourFree_iff f).mpr g⟩,
    Row.system,Row.system.onto_iff.mp ?_,Row.system.all_iff.mp ?_⟩
  · intro a
    rw [a.exact_clock]
    exact a.onto
  · intro a
    rw [a.exact_clock]
    exact a.free

theorem three_iff_loom :
    3 = sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} ↔
      ∃ (ι : Type) (_ : ι) (s : Machine ι), Live s ∧ ∀ a, s.Clear a := by
  rw [Erdos195.three_iff]
  refine ⟨complete,?_⟩
  rintro ⟨ι,a,s,_,c⟩
  exact ⟨s.rank a,s.injective a,s.free_of_clear c a⟩

open RayMerge in
theorem no_cross_iff :
    (∃ A B : Ray, Function.Injective A ∧ Function.Injective B ∧
        Clean A ∧ Clean B ∧ NoCross A B) ↔
      ∃ (ι : Type) (_ : ι) (s : Machine ι), Live s ∧ ∀ a, s.Clear a :=
  three_iff_no_cross.symm.trans three_iff_loom

end Erdos195.Loom

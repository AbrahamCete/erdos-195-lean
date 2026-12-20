import Erdos195.Fold
import Erdos195.Probe

/-! # The least back set and an exact reachability criterion -/

namespace Erdos195.Fold

inductive Forced (p : Ranking) (n : ℕ) (e : Preference) : ℤ → Prop where
  | start {x y : ℤ} (h : Demand p n x y) (hx : code e x < code e y) : Forced p n e x
  | follow {x b : ℤ} (h : Forced p n e x) (hb : Link p n e x b) : Forced p n e b

def Pass (p : Ranking) (n : ℕ) (e : Preference) : Prop :=
  Closed p n ∧ ∀ x y, Demand p n x y → code e y < code e x → ¬ Forced p n e y

variable {p : Ranking} {n : ℕ} {e : Preference} {B : Set ℤ} {R : RelationZ} {x M : ℤ}

/-- Every seed has magnitude at most 3M, and every new implication moves
from x to (x+2a)/3 with a old. In particular a finite search suffices. -/
theorem Forced.bound (hb : BoundedCut p n M) (h : Forced p n e x) :
    n ≤ p x ∧ InBox (-(3*M)) (3*M) x := by
  induction h with
  | @start x y hd _ =>
    have := hb _ (hd.1.trans hd.2.1)
    have := hb _ hd.2.1
    unfold InBox at *
    exact ⟨hd.2.2.1,by omega⟩
  | follow _ hl ih =>
    obtain ⟨a,ha,hy,_,_,he,_⟩ := hl
    have := hb _ ha
    unfold InBox at *
    exact ⟨hy,by omega⟩

theorem Forced.finite (hp : Function.Injective p) (n : ℕ) (e : Preference) :
    {x | Forced p n e x}.Finite := by
  obtain ⟨D,hD⟩ := radius hp n
  have hb : BoundedCut p n D := by
    intro x hx
    have := mt (hD _) (not_le_of_gt hx)
    unfold InBox
    omega
  exact (Set.finite_Icc (-(3*(D:ℤ))) (3*(D:ℤ))).subset (fun _ hx =>
    (Forced.bound hb hx).2)

theorem Forced.least (ht : Test p n e B) (h : Forced p n e x) : x ∈ B := by
  induction h with
  | start hd hl => exact (reverse.mp (ht.2.1 _ _ hd)).1 hl
  | follow _ hl ih => exact ht.2.2 _ _ hl ih

theorem Test.pass (ht : Test p n e B) : Pass p n e := by
  refine ⟨ht.1,?_⟩
  intro x y hd hlt h
  exact (reverse.mp (ht.2.1 _ _ hd)).2.1 hlt (h.least ht)

theorem Pass.test (h : Pass p n e) : Test p n e {x | Forced p n e x} :=
  ⟨h.1,fun _ _ hd => reverse.mpr ⟨Forced.start hd,h.2 _ _ hd,hd.ne⟩,
    fun _ _ h₁ h₂ => Forced.follow h₂ h₁⟩

/-- No disjunction over arbitrary sets is necessary. A successful
fold always admits a canonical completion with finite back set. -/
theorem criterion (hp : Function.Injective p) :
    (∃ B : Set ℤ, ∃ R, Completion p n R ∧ Agrees p n R e B) ↔ Pass p n e := by
  constructor
  · rintro ⟨_,_,h,ht⟩
    exact (required hp h ht).pass
  · intro h
    exact ⟨_,h.test.finish hp⟩

theorem canonical (hp : Function.Injective p) (h : Pass p n e) :
    ∃ B : Set ℤ, B.Finite ∧
      (∀ B' R, Completion p n R → Agrees p n R e B' → B ⊆ B') ∧
      ∃ R, Completion p n R ∧ Agrees p n R e B :=
  ⟨_,Forced.finite hp n e,fun _ _ hc ha _ hx => Forced.least (required hp hc ha) hx,
    h.test.finish hp⟩

end Erdos195.Fold

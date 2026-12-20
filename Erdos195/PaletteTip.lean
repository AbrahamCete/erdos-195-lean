import Erdos195.PaletteCone
import Erdos195.PaletteReach

/-!
# A single exceptional class below a uniform ceiling

A tip follows one binary path and puts the ceiling label on every
sibling it leaves behind. The path can stop at any depth.
-/

namespace Erdos195.Palette

inductive Tip (M : ℕ) : ℕ → (ℤ → ℕ) → Prop
  | flat {k f a} (le : a ≤ M) (eq : ∀ x, f x = a) : Tip M k f
  | node {k f j i} (bits : j+i = 1) (route : Tip M k (part j f))
      (rest : ∀ x, part i f x = M) : Tip M (k+1) f

/-- All along a slow branch one may discard a uniform fast child.
The final node may instead have one exceptional fast class. -/
inductive Stair : ℕ → (ℤ → ℕ) → Prop
  | tip {k f M} (h : Tip M k f) : Stair k f
  | step {k f j i} (bits : j+i = 1) (order : Before (part j f) (part i f))
      (same : Flat (part j f)) (rest : Stair k (part i f)) : Stair (k+1) f

variable {f : ℤ → ℕ} {j i k M : ℕ} {x y : ℤ}

theorem bit_cases (h : j+i = 1) : j = 0 ∧ i = 1 ∨ j = 1 ∧ i = 0 := by omega

theorem read_part (h : x%2 = (j:ℤ)) : part j f (x/2) = f x := by
  unfold part
  rw [show 2*(x/2)+(j:ℤ) = x by omega]

theorem Binary.node (h : j+i = 1) (e : Before (part j f) (part i f))
    (l : Binary k (part j f)) (r : Binary k (part i f)) : Binary (k+1) f := by
  rcases bit_cases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨Or.inl e,l,r⟩
  exact ⟨Or.inr e,r,l⟩

theorem Binary.sides (g : Binary (k+1) f) :
    ∃ j i : ℕ, j+i = 1 ∧ Before (part j f) (part i f) ∧
      Binary k (part j f) ∧ Binary k (part i f) := by
  rcases g.1 with h|h
  · exact ⟨0,1,rfl,h,g.2⟩
  exact ⟨1,0,rfl,h,g.2.2,g.2.1⟩

theorem Flat.binary (h : Flat f) (k : ℕ) : Binary k f := by
  induction k generalizing f with
  | zero => exact h
  | succ k ih => exact ⟨Or.inl (fun _ _ => (h _ _).le),ih (fun _ _ => h _ _),ih (fun _ _ => h _ _)⟩

theorem Tip.laws (g : Tip M k f) :
    Binary k f ∧ (∀ x, f x ≤ M) ∧
    ∀ x y, f x < M → f y < M → f (2*x-y) = f x ∧ f x = f y := by
  induction g with
  | flat hl he =>
    exact ⟨Flat.binary (fun x y => (he x).trans (he y).symm) _,fun x => (he x).le.trans hl,
      fun x y _ _ => ⟨(he _).trans (he x).symm,(he x).trans (he y).symm⟩⟩
  | @node k f j i hb _ hr ih =>
    have on (x : ℤ) (hx : x%2 ≠ (j:ℤ)) : f x = M := by
      rw [← read_part (f := f) (j := i) (x := x) (by omega)]
      exact hr _
    refine ⟨Binary.node hb (fun x y => (ih.2.1 x).trans (hr y).ge)
      ih.1 (Flat.binary (fun x y => (hr x).trans (hr y).symm) k),?_,?_⟩
    · intro x
      by_cases hx : x%2 = (j:ℤ)
      · rw [← read_part (f := f) hx]; exact ih.2.1 _
      exact (on x hx).le
    intro x y hx hy
    have hu : x%2 = (j:ℤ) := by_contra fun h => hx.ne (on x h)
    have hv : y%2 = (j:ℤ) := by_contra fun h => hy.ne (on y h)
    have hh := ih.2.2 (x/2) (y/2) (by rwa [read_part hu]) (by rwa [read_part hv])
    rw [read_part hu,read_part hv] at hh
    unfold part at hh
    rwa [show 2*(2*(x/2)-y/2)+(j:ℤ) = 2*x-y by omega] at hh

theorem Tip.no_fork (g : Tip M k f) : NoFork f := by
  intro y h he
  by_contra! hh
  have ha := g.laws.2.1 y
  have hb := g.laws.2.1 (y+5*h)
  have hc := (g.laws.2.2 _ _ (he.trans_le hb) (hh.trans_le ha)).1
  rw [show 2*(y+3*h)-(y+h) = y+5*h by omega] at hc
  omega

end Erdos195.Palette

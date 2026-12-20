import Erdos195.PaletteTip

/-!
# A varying fast child forces a terminal tip

At each split this is a stronger statement than merely requiring at
least one of the children to be constant.
-/

namespace Erdos195.Palette

variable {f : ℤ → ℕ} {j i k M : ℕ}

theorem ceiling (hn : NoFork f) (bits : j+i = 1)
    (ord : Before (part j f) (part i f)) (g : Binary k (part j f))
    (hf : ¬ Flat (part j f)) :
    ∃ M, (∀ x, part i f x = M) ∧ (∀ x, part j f x ≤ M) := by
  have hw (v : ℤ) : ∃ t, part i f v ≤ part j f t := by
    let e := (j:ℤ)-i
    obtain ⟨t,ht⟩ := g.route hf v e (by unfold e; omega)
    have h := hn (2*v+i) (2*t+e)
    unfold part at ht
    rw [show 2*v+(i:ℤ)+3*(2*t+e) = 2*(v+3*t+e)+j by unfold e; omega,
      show 2*v+(i:ℤ)+5*(2*t+e) = 2*(v+5*t+2*e)+j by unfold e; omega,
      show 2*v+(i:ℤ)+(2*t+e) = 2*(v+t)+j by unfold e; omega] at h
    exact ⟨v+t,h ht⟩
  refine ⟨part i f 0,fun x => ?_,fun x => ord x 0⟩
  obtain ⟨a,ha⟩ := hw x
  obtain ⟨b,hb⟩ := hw 0
  exact le_antisymm (ha.trans (ord a 0)) (hb.trans (ord b x))

/-- The extra constraint seen by a child whose sibling is at the ceiling. -/
def Wall (M : ℕ) (f : ℤ → ℕ) : Prop :=
  ∀ x y, x%2 ≠ y%2 → f y < M → f (2*x-y) ≤ f x

theorem wall (hn : NoFork f) (bits : j+i = 1) (hc : ∀ x, part i f x = M) :
    Wall M (part j f) := by
  intro x y he hy
  by_contra! hh
  let z := 2*y+(j:ℤ)-(x-y)
  have hz : z%2 = (i:ℤ) := by unfold z; omega
  have hv : f z = M := (read_part hz).symm.trans (hc _)
  have h := hn z (x-y)
  rw [show z+3*(x-y) = 2*x+j by unfold z; omega,
    show z+5*(x-y) = 2*(2*x-y)+j by unfold z; omega,
    show z+(x-y) = 2*y+j by unfold z; omega,hv] at h
  exact hy.not_ge (h hh)

theorem Wall.uniform (h : Wall M f) (bound : ∀ x, f x ≤ M) (hn : ¬ Flat f)
    (bits : j+i = 1) (ord : Before (part j f) (part i f)) :
    ∀ x, part i f x = M := by
  have he : Flat (part i f) := by
    by_contra hv
    obtain ⟨a,b,ha,hd⟩ := across hv
    have hu : (a+b+(i:ℤ))%2 = j := by omega
    have hw := ord ((a+b+i)/2) a
    rw [read_part hu] at hw
    have hl := h (a+b+i) (2*a+i) (by omega) (ha.trans_le (bound _))
    rw [show 2*(a+b+(i:ℤ))-(2*a+i) = 2*b+i by omega] at hl
    exact ha.not_ge (hl.trans hw)
  intro x
  by_contra hq
  have hx : part i f x < M := lt_of_le_of_ne (bound _) hq
  have hi (y : ℤ) (hy : y%2 = (i:ℤ)) : f y = part i f x :=
    (read_part hy).symm.trans (he _ _)
  have hc (z : ℤ) : f z = part i f x := by
    by_cases hz : z%2 = (i:ℤ)
    · exact hi z hz
    have hl := h z (2*x+i) (by omega) hx
    rw [hi _ (by omega)] at hl
    have hg := ord (z/2) x
    rw [read_part (j := j) (x := z) (by omega)] at hg
    exact le_antisymm hg hl
  exact hn (fun a b => (hc a).trans (hc b).symm)

theorem Wall.tip (g : Binary k f) (hn : NoFork f) (h : Wall M f)
    (hb : ∀ x, f x ≤ M) : Tip M k f := by
  induction k generalizing f with
  | zero => exact .flat (hb 0) (fun x => g x 0)
  | succ k ih =>
    by_cases hf : Flat f
    · exact .flat (hb 0) (fun x => hf x 0)
    obtain ⟨j,i,bits,ord,hj,_⟩ := g.sides
    have hc := h.uniform hb hf bits ord
    exact .node bits (ih hj (hn.child j) (wall hn bits hc) (fun _ => hb _)) hc

theorem stair (g : Binary k f) (hn : NoFork f) : Stair k f := by
  induction k generalizing f with
  | zero => exact .tip (.flat (le_refl (f 0)) (fun x => g x 0))
  | succ k ih =>
    obtain ⟨j,i,bits,ord,hj,hi⟩ := g.sides
    by_cases hf : Flat (part j f)
    · exact .step bits ord hf (ih hi (hn.child i))
    obtain ⟨M,hc,hb⟩ := ceiling hn bits ord hj hf
    exact .tip (.node bits ((wall hn bits hc).tip hj (hn.child j) hb) hc)

end Erdos195.Palette

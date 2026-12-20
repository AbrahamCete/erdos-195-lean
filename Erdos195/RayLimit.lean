import Erdos195.RayDensity
import Erdos195.Enumerate

/-! # The limit of the paired construction has order type ω -/

namespace Erdos195.Ray

namespace Chain

variable {T : ℕ} {g : ℕ → ℕ} (c : Chain T g)

theorem later {i j : ℕ} (h : i ≤ j) :
    Grows (c.s i).t (c.s j).t ∧ (c.s i).A ⊆ (c.s j).A := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨Grows.refl _,Set.Subset.rfl⟩
  | succ j _ ih => exact ⟨ih.1.trans (c.grows j),ih.2.trans (c.more j)⟩

def rank (x : ℤ) := (c.s (x.natAbs+1)).t.p x

theorem fixed {i : ℕ} {x : ℤ} (h : (c.s i).t.Seen x) : c.rank x = (c.s i).t.p x := by
  rcases le_total i (x.natAbs+1) with hi | hi
  · exact (c.later hi).1.old x h
  · exact ((c.later hi).1.old x (c.covers _ _ le_rfl)).symm

theorem inj : Function.Injective c.rank := by
  intro x y he
  let i := x.natAbs+y.natAbs
  have hx := c.covers i x (by unfold i; omega)
  have hy := c.covers i y (by unfold i; omega)
  rw [c.fixed hx,c.fixed hy] at he
  exact (c.s (i+1)).t.inj hx he

theorem restrict {i : ℕ} {a b : ℤ} (h₁ : c.rank a < c.rank b)
    (h₂ : c.rank b < c.rank (2*b-a)) (h₃ : c.rank (2*b-a) < c.rank (3*b-2*a)) :
    a ∉ (c.s i).A ∧ 0 ≤ 2*b-a := by
  let j := i+a.natAbs+b.natAbs+(2*b-a).natAbs+(3*b-2*a).natAbs
  have ha := c.fixed (c.covers j a (by unfold j; omega))
  have hb := c.fixed (c.covers j b (by unfold j; omega))
  have hc := c.fixed (c.covers j (2*b-a) (by unfold j; omega))
  have hd := c.fixed (c.covers j (3*b-2*a) (by unfold j; omega))
  rw [ha,hb] at h₁
  rw [hb,hc] at h₂
  rw [hc,hd] at h₃
  obtain ⟨hn,hg⟩ := (c.s (j+1)).watch.restrict h₁ h₂ h₃
  exact ⟨fun h => hn ((c.later (by unfold j; omega : i ≤ j+1)).2 h),hg⟩

theorem enumerate {n : ℕ} (h : Seed (c.s 0).t n) :
    ∃ f : ℕ ≃ ℤ, (∀ i, i < n → f i = point i) ∧
      ∀ a b, f.symm a < f.symm b → c.rank a < c.rank b := by
  obtain ⟨f,hf⟩ := enumerate_ranking _ c.inj
  have hg (i : ℕ) : i ≤ c.rank (f i) := by
    induction i with
    | zero => omega
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (hf (Nat.lt_succ_self i)))
  have hp (i : ℕ) (hi : i < n) : c.rank (point i) = i := by
    have hh := h.exactAt _ hi
    rw [c.fixed (i := 0) (x := point i) (by unfold Tape.Seen; rw [hh,h.length]; exact hi)]
    exact hh
  refine ⟨f,?_,fun a b hab => by simpa using hf hab⟩
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    let j := f.symm (point i)
    have hj : f j = point i := f.apply_symm_apply _
    have hl := hg j
    rw [hj,hp _ hi] at hl
    have he : j = i := by
      by_contra hn
      have h' := ih j (by omega) (by omega)
      exact hn (point_strict.injective (h'.symm.trans hj))
    exact he ▸ hj

end Chain
end Erdos195.Ray

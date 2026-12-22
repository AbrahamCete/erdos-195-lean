import Erdos195.Conveyor
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Erdos195.InterpolateDirection

/-!
# Counting old points in sliding rows

Use the reversed time order. Absence of short outward triples,
together with the exclusion of inward fours, lets us advance a
whole dyadic row of old points with at most one loss. The argument
is local: only the specified spatial interval is used.
-/

namespace Erdos195.Outward

open Direction Finset

/-- Only decreasing ordered fours on this side are prohibited. -/
def Against (p : Ranking) := ∀ a t : ℤ, 0 ≤ a → 0 < t →
  p (a+3*t) < p (a+2*t) → p (a+2*t) < p (a+t) → p (a+t) < p a → False

/-- There is no increasing ordered triple of width strictly less than W. -/
def Gap (p : Ranking) (X W : ℕ) := ∀ a t : ℤ, (X:ℤ) ≤ a → 0 < t →
  a+2*t ≤ 10*X → 2*t < W → p a < p (a+t) → p (a+t) < p (a+2*t) → False

def mass (p : Ranking) (T a w : ℕ) : ℕ :=
  ∑ i ∈ range w, if p (↑(a+i)) < T then 1 else 0

variable {p : Ranking} {X W M a b m : ℕ}

/-- A broad comparison band allows a one-sided dyadic shift. -/
theorem slide {R : RelationZ} (hb : Broad R (↑(2*M))) (hm : M = 2^m)
    {i j : ℤ} (hi : 0 ≤ i) (hi' : i < M) (hj : 0 ≤ j) (hj' : j < M)
    (hr : R i j) : R i (j+M) := by
  obtain ⟨S,hs,eq⟩ := interpolate (2*M) hb
  have w : Corridor S 0 M :=
    ⟨hs.toLine,by omega,fun _ _ => ⟨hs.toLine,fun x d _ hd _ =>
      hs.falling x d hd,fun x d _ hd _ => hs.rising x d hd⟩⟩
  have h₀ : S i j := (eq _ _ (by omega) (by omega) (by omega) (by omega)).mp
    hr
  have he' : (M:ℤ) = 2^m := by exact_mod_cast hm
  have h₁ := w.advance (a := 0) le_rfl (by decide : (0:ℤ) < 1)
    (n := m) (by omega) (i := i) (j := j) (by omega) (by omega) (by omega) (by omega)
    (by simpa using h₀)
  simp only [one_mul,zero_add,← he'] at h₁
  exact (eq i (↑j+M) (by omega) (by omega) (by omega) (by omega)).mpr h₁

/-- A local shift of the earlier (in real time) endpoint. -/
private theorem swap (hp : Function.Injective p) (h : Against p) (g : Gap p X W)
    (hw : W ≤ X) (hm : M = 2^m) (hc : 524288*M ≤ W)
    (ha : 2*X ≤ a) (ha' : a ≤ 8*X) {i j : ℕ} (hi : i < M) (hj : j < M)
    (hr : p (↑(a+j)) < p (↑(a+i))) : p (↑(a+M+j)) < p (↑(a+i)) := by
  let R : RelationZ := fun u v => p (↑a+v) < p (↑a+u)
  have he : 0 < M := by rw [hm]; positivity
  have hd : Line R := by
    refine ⟨fun h₁ => not_lt_of_gt h₁,fun h₁ h₂ => h₂.trans h₁,?_⟩
    intro x y hne
    exact lt_or_gt_of_ne (hp.ne (fun hh => hne (add_left_cancel hh.symm)))
  have hb : Broad R (↑(2*M)) := by
    refine ⟨hd,?_,?_⟩
    · intro x t hx ht hu
      unfold R
      simp only [← add_assoc]
      exact fun h₁ h₂ => g (↑a+x) t (by omega) ht (by omega) (by omega) h₂ h₁
    · intro x t hx ht hu h₁ h₂ h₃
      unfold R at *
      simp only [← add_assoc] at h₁ h₂ h₃
      exact h (↑a+x) t (by omega) ht h₃ h₂ h₁
  have h₂ := slide hb hm (i := i) (j := j) (by omega) (by omega) (by omega)
    (by omega) (by simpa only [R,Nat.cast_add] using hr)
  unfold R at h₂
  rw [show (↑a:ℤ)+(↑j+M) = ↑(a+M+j) by omega,← Nat.cast_add] at h₂
  exact h₂

/-- One-sided stability of comparisons costs at most one occupied lane. -/
theorem mass_row (hp : Function.Injective p) (hm : 0 < M) (T : ℕ)
    (step : ∀ {i j : ℕ}, i < M → j < M → p (↑(a+j)) < p (↑(a+i)) →
      p (↑(b+j)) < p (↑(a+i))) :
    mass p T a M ≤ mass p T b M + 1 := by
  let lose (i : ℕ) := p (↑(a+i)) < T ∧ T ≤ p (↑(b+i))
  have unique (i j : ℕ) (hi : i < M) (hj : j < M) (li : lose i) (lj : lose j) : i = j := by
    rcases lt_trichotomy (p (↑(a+i))) (p (↑(a+j))) with h'|h'|h'
    · exact False.elim ((not_lt_of_ge li.2)
        ((step hj hi h').trans lj.1))
    · have := hp h'; omega
    · exact False.elim ((not_lt_of_ge lj.2)
        ((step hi hj h').trans li.1))
  have h₀ : ∃ j, j < M ∧ ∀ i, i < M → lose i → i = j := by
    by_cases hn : ∃ j, j < M ∧ lose j
    · obtain ⟨j,hj,h'⟩ := hn
      exact ⟨j,hj,fun i hi hl => unique i j hi hj hl h'⟩
    · exact ⟨0,hm,fun i hi hl => False.elim (hn ⟨i,hi,hl⟩)⟩
  obtain ⟨j,hj,hl⟩ := h₀
  have hs : ∑ i ∈ range M, (if i = j then 1 else 0 : ℕ) = 1 := by simp [hj]
  rw [← hs]
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hh := hl i (mem_range.mp hi)
  unfold lose at hh
  split_ifs <;> omega

theorem row (hp : Function.Injective p) (h : Against p) (g : Gap p X W)
    (hw : W ≤ X) (hm : M = 2^m) (hc : 524288*M ≤ W)
    (ha : 2*X ≤ a) (ha' : a ≤ 8*X) (T : ℕ) :
    mass p T a M ≤ mass p T (a+M) M + 1 :=
  mass_row hp (by rw [hm]; positivity) T (swap hp h g hw hm hc ha ha')

end Erdos195.Outward

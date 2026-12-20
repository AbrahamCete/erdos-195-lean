import Erdos195.HarbourCost

/-!
# A finite number of exceptional marker cylinders costs nothing

On a decreasing binary chain the split depths tend to infinity.
Passing a fixed marker at the split of an edge can occur only finitely
often: the first passage permanently excludes a whole cylinder.
-/

namespace Erdos195.Harbour

open Sieve Ray Filter

def Pass (e : Preference) (a : ℤ) (k : ℕ) (y : ℤ) :=
  Split k y a ∧ code e y < code e a

structure Chain (e : Preference) (x : ℕ → ℤ) (k : ℕ → ℕ) : Prop where
  split : ∀ i, Split (k i) (x (i+1)) (x i)
  before : ∀ i, code e (x (i+1)) < code e (x i)

namespace Chain

variable {e : Preference} {x : ℕ → ℤ} {k : ℕ → ℕ} (h : Chain e x k)
include h

theorem injective : Function.Injective x := by
  have ha : StrictAnti fun i => code e (x i) := strictAnti_nat_of_succ_lt h.before
  exact fun _ _ he => ha.injective (congrArg (code e) he)

theorem falls (t : ℕ) : Antitone fun i => label Set.univ e (x i) t := by
  apply antitone_nat_of_succ_le
  intro i
  rcases lt_or_ge (k i) t with hk | hk
  · exact (label_strict (h.split i) (Set.mem_univ _) (h.before i) hk).le
  · exact (tied (h.split i) hk).le

theorem deep (t : ℕ) : ∀ᶠ i in atTop, t ≤ k i := by
  classical
  let f (i : ℕ) := label Set.univ e (x i) t
  have hex : ∃ n, ∃ i, f i = n := ⟨_,0,rfl⟩
  obtain ⟨i,hi⟩ := Nat.find_spec hex
  filter_upwards [eventually_ge_atTop i] with j hj
  by_contra! hlt
  have hm : Nat.find hex ≤ f (j+1) := Nat.find_min' hex ⟨_,rfl⟩
  have hl : f (j+1) < f j :=
    label_strict (h.split j) (Set.mem_univ _) (h.before j) hlt
  have hn : f j ≤ f i := h.falls t hj
  omega

theorem no_return (a : ℤ) : ∀ᶠ i in atTop, ¬Pass e a (k i) (x (i+1)) := by
  by_cases ha : ∃ j, Pass e a (k j) (x (j+1))
  · obtain ⟨j,hj,hc⟩ := ha
    filter_upwards [eventually_ge_atTop j,h.deep (k j+1)] with i hi hd
    rintro ⟨s,_⟩
    have hu := label_strict hj (Set.mem_univ _) hc (Nat.lt_succ_self _)
    have hv := h.falls (k j+1) (Nat.succ_le_succ hi)
    exact (ne_of_lt (hv.trans_lt hu)) (tied s hd)
  · exact Eventually.of_forall fun i hi => ha ⟨i,hi⟩

theorem clear {A : Set ℤ} (hf : A.Finite) (L : ℕ) :
    ∀ᶠ i in atTop, L ≤ k i ∧ ∀ a ∈ A, ¬Pass e a (k i) (x (i+1)) :=
  (h.deep L).and ((eventually_all_finite hf).mpr fun a _ => h.no_return a)

end Chain

/-- All short splits, all passages past a finite set of markers and
all active steps in the variable precision budget are allowed. -/
def Request (D : Set ℕ) (u : ℕ → ℕ) (e : Preference) (A : Set ℤ) (L M : ℕ)
    (y x : ℤ) := ∃ k, Split k y x ∧ code e y < code e x ∧ y.natAbs ≤ 2*x.natAbs+M ∧
      (k < L ∨ (∃ a ∈ A, Pass e a k y) ∨
        (k ∈ D ∧ (Stable y x ∨ y.natAbs ≤ 2*x.natAbs ∧ k < u (2*y.natAbs).log2)))

theorem wellFounded {D : Set ℕ} {u : ℕ → ℕ} (hd : Free D u) (hm : Monotone u)
    (e : Preference) {A : Set ℤ} (hf : A.Finite) (L M : ℕ) :
    WellFounded (Request D u e A L M) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨?_⟩
  rintro ⟨x,h⟩
  unfold Request at h
  choose k sk ho hw ht using h
  have c : Chain e x k := ⟨sk,ho⟩
  obtain ⟨j,hj⟩ := eventually_atTop.mp (c.clear hf L)
  obtain ⟨v,hv⟩ := endowment D u e (x j)
  obtain ⟨N,hN⟩ := hd.spill v
  have all (i : ℕ) : Budget D u e v (x (j+i)) := by
    induction i with
    | zero => exact hv
    | succ i ih =>
      obtain ⟨hl,ha⟩ := hj (j+i) (by omega)
      rcases ht (j+i) with hh | ⟨a,hs,hp⟩ | ⟨hm',ht'⟩
      · omega
      · exact False.elim (ha a hs hp)
      · exact ih.step hm (sk _) (ho _) hm' ht'
  apply Set.infinite_range_of_injective (f := fun i => x (j+i))
    (fun _ _ he => Nat.add_left_cancel (c.injective he))
  apply (Set.finite_Icc (-(2^N:ℤ)) (2^N)).subset
  rintro _ ⟨i,rfl⟩
  have hh : ((x (j+i)).natAbs : ℤ) ≤ 2^N := by exact_mod_cast (all i).bound hN
  exact Set.mem_Icc.mpr (by dsimp; omega)

end Erdos195.Harbour

import Erdos195.Shortcut

/-!
# Short paths certifying progress through arbitrary linear orders

A non-rise can shortcut any distance in one free move. A strict rise must
be by a unit step, and costs one. The minimum route cost is the largest
unit-rise potential respecting the forward non-rises, normalized at zero.
-/

namespace Erdos195.Shortcut

variable {α : Type*} [LinearOrder α]

/-- Progressions are taken in index order; ties in values do not count as rises. -/
def Avoid (p : ℕ → α) (n : ℕ) : Prop :=
  ∀ i h, i+3*h ≤ n → p i < p (i+h) → p (i+h) < p (i+2*h) →
    p (i+2*h) < p (i+3*h) → False

/-- A path from 0 to n with exactly k paid unit ascents. -/
inductive Route (p : ℕ → α) : ℕ → ℕ → Prop
  | start : Route p 0 0
  | paid {i k} : Route p i k → p i < p (i+1) → Route p (i+1) (k+1)
  | skip {i j k} : Route p i k → i < j → p j ≤ p i → Route p j k

variable {p : ℕ → α} {n i j k : ℕ}

theorem reachable (p : ℕ → α) (n : ℕ) : ∃ k, Route p n k := by
  induction n with
  | zero => exact ⟨0, .start⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := ih
    rcases lt_or_ge (p n) (p (n+1)) with hr | hr
    · exact ⟨k+1, h.paid hr⟩
    · exact ⟨k, h.skip (by omega) hr⟩

noncomputable def cost (p : ℕ → α) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (reachable p n)

theorem shortest (p : ℕ → α) (n : ℕ) : Route p n (cost p n) := by
  classical
  exact Nat.find_spec (reachable p n)

theorem Route.minimal (h : Route p n k) : cost p n ≤ k := by
  classical
  exact Nat.find_min' (reachable p n) h

@[simp] theorem cost_zero (p : ℕ → α) : cost p 0 = 0 :=
  Nat.eq_zero_of_le_zero (Route.start (p := p)).minimal

theorem cost_step (p : ℕ → α) (n : ℕ) : cost p (n+1) ≤ cost p n + 1 := by
  rcases lt_or_ge (p n) (p (n+1)) with hr | hr
  · exact ((shortest p n).paid hr).minimal
  · exact (((shortest p n).skip (by omega) hr).minimal).trans (by omega)

theorem cost_order (hij : i ≤ j) (h : cost p i < cost p j) : p i < p j := by
  by_contra! h'
  have he : i < j := hij.lt_of_ne (by rintro rfl; omega)
  exact h.not_ge ((shortest p i).skip he h').minimal

/-- Dual characterization: every admissible potential is bounded by the cost. -/
theorem maximal {q : ℕ → ℕ} (hr : UnitRise q n)
    (ho : ∀ i j, i < j → j ≤ n → q i < q j → p i < p j) :
    q n ≤ q 0 + cost p n := by
  suffices hh : ∀ j k, Route p j k → j ≤ n → q j ≤ q 0 + k from
    hh _ _ (shortest p n) le_rfl
  intro j k h
  induction h with
  | start => simp
  | @paid i k _ _ ih =>
    intro he
    have := ih (by omega)
    have := hr i (by omega)
    omega
  | @skip i j k _ hij hp ih =>
    intro he
    exact (le_of_not_gt fun h' => hp.not_gt (ho i j hij he h')).trans (ih (by omega))

theorem cost_square (h : Avoid p n) : cost p n ^ 2 ≤ 1024*n := by
  have hs : Safe (cost p) n := by
    intro i d hi h1 h2 h3
    exact h i d hi (cost_order (by omega) h1) (cost_order (by omega) h2)
      (cost_order (by omega) h3)
  simpa only [cost_zero, Nat.sub_zero] using square hs (fun j _ => cost_step p j)

theorem path (h : Avoid p n) : ∃ k, Route p n k ∧ k^2 ≤ 1024*n :=
  ⟨_, shortest p n, cost_square h⟩

/-- The selected indices are all ascents, and their half-open value intervals
together cover the full half-open interval from the first value to the last. -/
def Bridges (p : ℕ → α) (n : ℕ) (s : Finset ℕ) : Prop :=
  (∀ i ∈ s, i < n ∧ p i < p (i+1)) ∧
  ∀ t, p 0 ≤ t → t < p n → ∃ i ∈ s, p i ≤ t ∧ t < p (i+1)

theorem Route.bridges (h : Route p n k) : ∃ s, Bridges p n s ∧ s.card ≤ k := by
  induction h with
  | start =>
    exact ⟨∅, ⟨by simp,fun _ ha hb => (hb.not_ge ha).elim⟩, le_rfl⟩
  | @paid i k _ h' ih =>
    obtain ⟨s,⟨hs,hb⟩,hc⟩ := ih
    refine ⟨insert i s,⟨?_,?_⟩,(Finset.card_insert_le i s).trans (by omega)⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨by omega,h'⟩
      · exact ⟨(hs j hj).1.trans (by omega),(hs j hj).2⟩
    · intro t h0 ht
      rcases lt_or_ge t (p i) with hti | hti
      · obtain ⟨j,hj,h⟩ := hb t h0 hti
        exact ⟨j,Finset.mem_insert_of_mem hj,h⟩
      · exact ⟨i,Finset.mem_insert_self _ _,hti,ht⟩
  | @skip i j k _ hij hp ih =>
    obtain ⟨s,⟨hs,hb⟩,hc⟩ := ih
    exact ⟨s, ⟨fun a ha => ⟨(hs a ha).1.trans hij,(hs a ha).2⟩,
      fun t h0 ht => hb t h0 (ht.trans_le hp)⟩,hc⟩

theorem cover (h : Avoid p n) : ∃ s, Bridges p n s ∧ s.card^2 ≤ 1024*n := by
  obtain ⟨s,hs,hc⟩ := (shortest p n).bridges
  exact ⟨s,hs,(Nat.pow_le_pow_left hc _).trans (cost_square h)⟩

end Erdos195.Shortcut

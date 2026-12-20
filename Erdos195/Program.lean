import Erdos195.Capacity

/-!
# An adaptive clock for an arbitrary divergent gauge

Each low word is assigned its own finite budget of heights. Covering
starts at the all-losing path so that old markers are isolated without
imposing a depth proportional to every height.
-/

namespace Erdos195.Thin.Coding

open Ray

def Control (G : ℕ → ℕ) (K : ℕ) : Law := fun e x h j =>
  K ≤ j ∧ 1024 * ((K+1)*(G (100*scale h) + 1)) ≤ 2^j ∧
  ((∀ t, K ≤ t → key e x t = true) → 16*h+10 ≤ j)

variable {G : ℕ → ℕ} {K : ℕ}

/-- The all-losing path has height l. It is enough to pad the
*whole word* to depth 16l+10, a fixed surcharge for this application
of the divergence hypothesis. -/
theorem one_word (hg : Monotone G) (hG : Capacity G) (l : ℕ) (hl : K < l) :
    ∃ u, l < u ∧ Nonempty (Layout (Control G K) K l u) := by
  let s := 16*l+10
  obtain ⟨u,hu,h⟩ := unbounded hg hG s l
  obtain ⟨A⟩ := fill (demand_mono hg s) le_rfl
    (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.sub_le (demand G s u) K)) h)
  refine ⟨u,hu,⟨A.change ?_⟩⟩
  intro e x j hd
  change demand G s (A.run e x) ≤ j at hd
  have hs : 16*l+10 ≤ j := by unfold demand s at hd; omega
  refine ⟨by omega,?_,fun hx => by rw [A.bottom hx]; exact hs⟩
  have hh : K+1 ≤ s+1 := by unfold s; omega
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh))
    ((sufficient G s _).trans (Nat.pow_le_pow_right (by decide) hd))

/-- Concatenate the low words. Their budgets need not be equal. -/
theorem cover (hg : Monotone G) (hG : Capacity G) (t l : ℕ)
    (ht : t ≤ K) (hl : K < l) :
    ∃ u, l < u ∧ Nonempty (Layout (Control G K) t l u) := by
  rcases ht.eq_or_lt with hh | hh
  · subst t
    exact one_word hg hG l hl
  obtain ⟨m,hm,⟨R⟩⟩ := cover hg hG (t+1) l hh hl
  obtain ⟨u,hu,⟨L⟩⟩ := cover hg hG (t+1) m hh (hl.trans hm)
  exact ⟨u,hm.trans hu,⟨R.join L⟩⟩
termination_by K-t

theorem protected_path {u : ℕ} (A : Layout (Control G K) 0 (K+1) u)
    (hk : 100 ≤ K) (e : Preference) {a b : ℤ} (ha : a.natAbs ≤ K)
    (hb : b.natAbs ≤ 19*scale (A.run (nextPref e K K) b)) (hn : a ≠ b) :
    A.run (nextPref e K K) a ≠ A.run (nextPref e K K) b := by
  intro he
  rw [← he] at hb
  obtain ⟨k,s⟩ := split_exists hn
  have hkey (j : ℕ) (hj : K ≤ j) : key (nextPref e K K) a j = true := by
    have hh := old_skip e hk ha (j+1)
    have h := before_skip (by omega : j-K < skip K (j+1) (nextPref e K K) a)
    rwa [Nat.add_sub_of_le hj] at h
  have hd := (A.lock s (Nat.zero_le _) he).2.2 hkey
  have hw := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  rw [pow_add] at hw
  have hl := (A.range (nextPref e K K) a).1
  have ht := Nat.lt_two_pow_self (n := 16 * A.run (nextPref e K K) a)
  unfold scale at hb
  exact lt_irrefl k (s.low (by omega))

def Fine (G : ℕ → ℕ) (P : Device K) := ∀ {k : ℕ} {e : Preference} {x y : ℤ},
  Split k x y → P.run e x = P.run e y →
    1024*((K+1)*(G (100*scale (P.run e x))+1)) ≤ 2^k

theorem devices (hg : Monotone G) (hG : Capacity G) (K : ℕ) :
    ∃ P : Device K, Fine G P := by
  obtain ⟨u,_,⟨A⟩⟩ := cover hg hG 0 (K+1) (Nat.zero_le K) (by omega)
  let P : Device K := {
    cost := u
    run := A.run
    bounds := fun e x => ⟨(A.range e x).1,(A.range e x).2.le⟩
    mono := by
      intro e x y h
      obtain ⟨k,s⟩ := split_exists (show x ≠ y from fun he => h.ne (congrArg _ he))
      exact A.mono s (Nat.zero_le _) h
    depth := fun s he => (A.lock s (Nat.zero_le _) he).1
    copy := fun s he => A.copy s (Nat.zero_le _) he
    alone := protected_path A }
  exact ⟨P,fun s he => (A.lock s (Nat.zero_le _) he).2.1⟩

end Erdos195.Thin.Coding

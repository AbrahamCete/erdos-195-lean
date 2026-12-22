import Erdos195.ReelTransfer

/-!
# No signed binary phase stream works

The orientations can be entirely nonperiodic, and the clocks in equal
depths need not agree. The tests on the successive second child alone
already fail with a bound in terms of actual visit times.
-/

namespace Erdos195.Reel

def suffix (s : Stream) (k : ℕ) : Stream := fun i => s (k+i)

theorem suffix_next (s : Stream) (k : ℕ) :
    suffix s (k+1) = tail (suffix s k) := by
  funext i
  simp only [suffix, tail, Nat.add_right_comm k 1 i, Nat.add_assoc]

def run (s : Stream) (p : Ranking) : ℕ → Ranking
  | 0 => p
  | k+1 => child (run s p k) (code (suffix s k))

variable {p : Ranking}

theorem descend (s : Stream) (i : Function.Injective p) (h : FourFree p) (k : ℕ) :
    Function.Injective (run s p k) ∧ FourFree (run s p k) := by
  induction k with
  | zero => exact ⟨i,h⟩
  | succ k ih =>
    let d := turn (code (suffix s k))
    refine ⟨?_, ?_⟩
    · intro x y he
      have v : 1+d*x = 1+d*y := ih.1 (a₁ := 1+d*x) (a₂ := 1+d*y) he
      unfold d turn at v
      split at v <;> omega
    intro x y a b c
    change run s p k (1+d*y) < run s p k (1+d*(2*y-x)) at b
    change run s p k (1+d*(2*y-x)) < run s p k (1+d*(3*y-2*x)) at c
    rw [show 1+d*(2*y-x) = 2*(1+d*y)-(1+d*x) by ring] at b c
    rw [show 1+d*(3*y-2*x) = 3*(1+d*y)-2*(1+d*x) by ring] at c
    exact ih.2 _ _ a b c

/-- At every starting depth K a bounded local test fails within
the current gap between the two clocks. -/
theorem escape (s : Stream) (i : Function.Injective p) (h : FourFree p) (K : ℕ) :
    ∃ k, K ≤ k ∧ k ≤ K +
        (cap (run s p K) (code (suffix s K)%16) - run s p K 0) ∧
      ¬ Local (run s p k) (code (suffix s k)) := by
  let L := cap (run s p K) (code (suffix s K)%16)
  let m := L - run s p K 0
  by_contra! h'
  have all (j : ℕ) (u : j ≤ m) : Local (run s p (K+j)) (code (suffix s (K+j))) :=
    h' _ (by omega) (Nat.add_le_add_left u _)
  have cost (j : ℕ) (u : j ≤ m) :
      run s p K 0 + j ≤ run s p (K+j) 0 ∧
        cap (run s p (K+j)) (code (suffix s (K+j))%16) ≤ L := by
    induction j with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ j ih =>
      have t := ih (by omega)
      have good := all j (by omega)
      obtain ⟨a,b⟩ := descend s i h (K+j)
      rw [← Nat.add_assoc K, run, suffix_next]
      exact ⟨Nat.succ_le_of_lt (t.1.trans_lt good.advance), (good.hold a b).trans t.2⟩
  have t := cost m le_rfl
  have v := (all m le_rfl).floor
  omega

variable {s : Stream}

theorem Seeded.descend (a : Seeded s p) (k : ℕ) :
    Seeded (suffix s k) (run s p k) := by
  induction k with
  | zero =>
    rw [show suffix s 0 = s by funext i; simp [suffix]]
    exact a
  | succ k ih =>
    rw [run,suffix_next]
    exact ih.down

theorem Seeded.obstruction (a : Seeded s p) (i : Function.Injective p) :
    ¬ FourFree p := by
  intro h
  obtain ⟨k,_,_,e⟩ := escape s i h 0
  exact e (a.descend k).test

end Erdos195.Reel

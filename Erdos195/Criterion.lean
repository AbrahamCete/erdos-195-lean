import Erdos195.Binary
import Erdos195.Barrier

/-! # Exact binary-tail criterion

This characterizes the admissible finite cuts used in the obstruction.
The binary order on the infinite remainder is auxiliary, not an
enumeration. No restriction is imposed on the sign of a common difference.
-/

namespace Erdos195

def Splice (p : Ranking) (n : ℕ) (e : Preference) (x y : ℤ) : Prop :=
  (p x < n ∧ p x < p y) ∨ (n ≤ p x ∧ n ≤ p y ∧ code e x < code e y)

def Safe (p : Ranking) (n : ℕ) : Prop :=
  ∃ e, ∀ x y, Splice p n e x y → Splice p n e y (2*y-x) →
    Splice p n e (2*y-x) (3*y-2*x) → False

variable {p : Ranking} {n : ℕ} {e : Preference} {x y z : ℤ}

theorem splice_asymm (h : Splice p n e x y) (h' : Splice p n e y x) : False := by
  rcases h with ⟨_, hx⟩ | ⟨_, _, hx⟩ <;> rcases h' with ⟨_, hy⟩ | ⟨_, _, hy⟩
  · exact lt_asymm hx hy
  · omega
  · omega
  · exact lt_asymm hx hy

theorem splice_trans (h : Splice p n e x y) (h' : Splice p n e y z) :
    Splice p n e x z := by
  rcases h with ⟨ha, hx⟩ | ⟨ha, _, hx⟩ <;> rcases h' with ⟨_, hy⟩ | ⟨_, hz, hy⟩
  · exact Or.inl ⟨ha, hx.trans hy⟩
  · exact Or.inl ⟨ha, ha.trans_le hz⟩
  · omega
  · exact Or.inr ⟨ha, hz, hx.trans hy⟩

theorem splice_total (hp : Function.Injective p) (h : x ≠ y) :
    Splice p n e x y ∨ Splice p n e y x := by
  have he : p x ≠ p y := hp.ne h
  by_cases hn : n ≤ p x ∧ n ≤ p y
  · rcases lt_or_gt_of_ne ((code_injective e).ne h) with hxy | hyx
    · exact Or.inl (Or.inr ⟨hn.1, hn.2, hxy⟩)
    · exact Or.inr (Or.inr ⟨hn.2, hn.1, hyx⟩)
  · rcases lt_or_gt_of_ne he with hxy | hyx
    · exact Or.inl (Or.inl ⟨by omega, hxy⟩)
    · exact Or.inr (Or.inl ⟨by omega, hyx⟩)

theorem Safe.good (h : Safe p n) (hp : Function.Injective p) : Good p n := by
  obtain ⟨e, he⟩ := h
  constructor
  · intro a b hab hbc hc
    have hn : a ≠ b := hp.ne_iff.mp (ne_of_lt hab)
    apply lt_of_le_of_ne
    · exact le_of_not_gt (fun hcd => he a b (Or.inl ⟨hab.trans (hbc.trans hc), hab⟩)
        (Or.inl ⟨hbc.trans hc, hbc⟩) (Or.inl ⟨hc, hcd⟩))
    · exact hp.ne (by omega)
  · intro k r
    have hquiet : Quiet (zoom p k r) n (1 - bit e k r) := by
      intro a b hb hex
      obtain ⟨hd, hab, hbn, hc, hD⟩ := hex
      have hh := he (2^k*a+r) (2^k*b+r) (Or.inl ⟨hab.trans hbn, hab⟩)
      rw [show (2:ℤ)*(2^k*b+r)-(2^k*a+r) = 2^k*(2*b-a)+r by ring,
          show (3:ℤ)*(2^k*b+r)-2*(2^k*a+r) = 2^k*(3*b-2*a)+r by ring] at hh
      apply hh (Or.inl ⟨hbn, hbn.trans_le hc⟩) (Or.inr ⟨hc, hD, ?_⟩)
      have := bit_cases e k r
      exact (code_split e k r (a := 2*b-a) (b := 3*b-2*a) (by omega)).mpr (by omega)
    rcases bit_cases e k r with hb | hb
    · right
      simpa [hb] using hquiet
    · left
      simpa [hb] using hquiet

noncomputable def tailChoice (p : Ranking) (n : ℕ) : Preference := by
  classical
  exact fun k r => if Quiet (zoom p k r) n 0 then 1 else 0

theorem chosen_quiet (hc : Compatible p n) (k : ℕ) {r : ℤ} (hr : 0 ≤ r)
    (hu : r < 2^k) : Quiet (zoom p k r) n (1-bit (tailChoice p n) k r) := by
  classical
  rw [bit_canonical _ k hr hu]
  by_cases hq : Quiet (zoom p k r) n 0
  · simp [tailChoice, hq]
  · simpa [tailChoice, hq] using (hc k r).resolve_left hq

theorem Compatible.reverse (hc : Compatible p n) (hxy : p x < p y) (hy : p y < n)
    (hz : n ≤ p (2*y-x)) (hw : n ≤ p (3*y-2*x)) :
    ¬ code (tailChoice p n) (2*y-x) < code (tailChoice p n) (3*y-2*x) := by
  obtain ⟨k,r,a,b,hr,hu,hd,rfl,rfl⟩ := first_split x y (fun he =>
    (ne_of_lt hxy) (congrArg p he))
  intro h
  rw [show (2:ℤ)*(2^k*b+r)-(2^k*a+r) = 2^k*(2*b-a)+r by ring] at hz h
  rw [show (3:ℤ)*(2^k*b+r)-2*(2^k*a+r) = 2^k*(3*b-2*a)+r by ring] at hw h
  have he := (code_split (tailChoice p n) k r (a := 2*b-a)
    (b := 3*b-2*a) (by omega)).mp h
  exact chosen_quiet hc k hr hu a b (by omega) ⟨hd, hxy, hy, hz, hw⟩

theorem Good.safe (h : Good p n) : Safe p n := by
  refine ⟨tailChoice p n, ?_⟩
  intro x y hxy hyz hzw
  by_cases hy : n ≤ p y
  · have hy' : n ≤ p (2*y-x) ∧ code (tailChoice p n) y < code (tailChoice p n) (2*y-x) :=
      (hyz.resolve_left (fun hm => not_lt_of_ge hy hm.1)).2
    have hz' := (hzw.resolve_left (fun hm => not_lt_of_ge hy'.1 hm.1)).2.2
    exact binary_no_three hy'.2 (by
      rw [show 2*(2*y-x)-y = 3*y-2*x by ring]
      exact hz')
  have hab := (hxy.resolve_right (fun hm => hy hm.2.1)).2
  have hbc := (hyz.resolve_right (fun hm => hy hm.1)).2
  rcases hzw with ⟨hc, hcd⟩ | ⟨hc, hd, hcd⟩
  · exact lt_asymm hcd (h.1 x y hab hbc hc)
  · exact h.2.reverse hab (lt_of_not_ge hy) hc hd hcd

/-- The arithmetic tests are necessary and sufficient for an actual
four-free binary-tail completion. -/
theorem binary_tail_iff (hp : Function.Injective p) : Safe p n ↔ Good p n :=
  ⟨fun h => h.good hp, Good.safe⟩

/-- Direct single-binary-block extension cannot be iterated cofinally,
even when the preference at every node can change at every step. -/
theorem no_binary_iteration (hp : Function.Injective p) (s : ℕ → ℕ)
    (hco : ∀ n : ℕ, ∃ t, n ≤ s t) (hmono : Monotone s)
    (hs : ∀ t, Safe p (s t))
    (hblk : ∀ t, ∃ e : Preference, ∀ x y, s t ≤ p x → p x < p y → p y < s (t+1) →
      code e x < code e y) : False := by
  obtain ⟨t, _, _, hcost⟩ :=
    unbounded_block_cost hp s hco hmono (fun t => (hs t).good hp) 1 0
  obtain ⟨e, he⟩ := hblk t
  have hbl : Blocks p (s t) (s (t+1)) (fun _ => 0) :=
    binary_blocks (fun _ _ _ => le_rfl) (fun _ => e)
      (fun x y hx hxy hy _ => he x y hx hxy hy)
  exact Nat.not_succ_le_self 0 (hcost _ hbl)

end Erdos195

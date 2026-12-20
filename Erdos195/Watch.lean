import Erdos195.Bridge

/-!
# Gluing the two rays

At paired cuts, opposite preferences (after reflection) allow a fresh
negative interval to be protected. Its negative-to-negative pairs may
put obligations on the positive ray; these are recorded separately.
-/

namespace Erdos195.Ray

/-- The active set A includes every nonnegative start. Each active negative
start comes with the whole negative interval above it already visited. -/
structure Between (t : Tape) (e e' : Preference) (A : Set ℤ) : Prop where
  pos : Stable A t e
  neg : Stable Set.univ t.revTape e'
  active : ∀ a, 0 ≤ a → a ∈ A
  marked : ∀ a ∈ A, ∀ b, a ≤ b → b < 0 → t.Seen b
  shield : ∀ a b, t.p a < t.p b → t.Seen b → 0 ≤ b → b < a →
    ∀ z, -a ≤ z → z < 0 → t.p z < t.p b
  cross : ∀ a ∈ A, ∀ b, t.p a < t.p b → b < 0 → 0 ≤ 2*b-a →
    t.p (2*b-a) < t.p b ∨ Reversed t e (2*b-a) (3*b-2*a)

abbrev Watch (t : Tape) (e : Preference) (A : Set ℤ) := Between t e (dual e) A

/-- Only the active starts and the seen nonnegative values matter when
changing the positive key. Far inactive negative values can be ignored. -/
theorem Between.join {t : Tape} {e f : Preference} {A : Set ℤ} {M K : ℕ}
    (w : Between t e f A) (hs : Scope t A M)
    (hd : 2*M < 2^K) (he : ∀ j, j < K → e j = dual f j) :
    Watch t (dual f) A := by
  refine ⟨w.pos.change_on hs hd he, by rw [dual_dual]; exact w.neg,
    w.active,w.marked,w.shield,?_⟩
  intro a ha b hab hb hg
  rcases w.cross _ ha _ hab hb hg with ht | h' | ⟨hn,h⟩
  · exact .inl ht
  · exact .inr (.inl h')
  have hm := hs a (w.marked _ ha _ le_rfl (by omega)) (.inr ha)
  obtain ⟨k,s⟩ := split_exists (by omega : a ≠ b)
  exact .inr (.inr ⟨hn,(s.last.symm.congr (he k (s.low (lt_of_le_of_lt (by omega) hd)))).mp h⟩)

theorem Watch.restrict {t : Tape} {e : Preference} {A : Set ℤ} (h : Watch t e A)
    {a b : ℤ} (hab : t.p a < t.p b) (hbc : t.p b < t.p (2*b-a))
    (hcd : t.p (2*b-a) < t.p (3*b-2*a)) : a ∉ A ∧ 0 ≤ 2*b-a := by
  have hc : 0 ≤ 2*b-a := by
    by_contra! hneg
    rcases lt_or_ge b 0 with hb | hb
    · have h₁ : 2*rev b-rev a = rev (2*b-a) := by unfold rev; omega
      have h₂ : 3*rev b-2*rev a = rev (3*b-2*a) := by unfold rev; omega
      apply h.neg.forces (a := rev a) (b := rev b) (Set.mem_univ _)
        (by unfold rev; omega) (by unfold rev; omega)
      · simpa using hab
      · simpa [h₁] using hbc
      · simpa [h₁,h₂] using hcd
    · exact lt_asymm hbc (h.shield _ _ hab (hbc.trans_le (t.bound _)) hb (by omega)
        _ (by omega) hneg)
  refine ⟨fun ha => ?_, hc⟩
  rcases lt_or_ge b 0 with hb | hb
  · have h' := (h.cross a ha b hab hb hc).resolve_left (not_lt.mpr hbc.le)
    exact (h'.resolve_left (not_lt.mpr hcd.le)).1 (hcd.trans_le (t.bound _))
  · exact h.pos.forces ha hb hc hab hbc hcd

end Erdos195.Ray

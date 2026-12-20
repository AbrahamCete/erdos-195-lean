import Erdos195.Batch

/-! # The external-marker extension lemma -/

namespace Erdos195.Ray

namespace Step

variable {A : Set ℤ} {t u : Tape} {e : Preference} {M K : ℕ} {F : Set ℤ}
    {q f : Preference} (h : Step A t u e M K F q f) (st : Stable A t e) {a b : ℤ}

include h st

theorem down {x y : ℤ} (hx : u.Seen x) (hy : 0 ≤ y) (hyx : y < x) (hn : ¬u.Seen y) :
    code f x < code f y := by
  obtain ⟨k,s⟩ := split_exists hyx.ne'
  by_cases ho : t.Seen x
  · have hm := h.scope x ho (.inl (by omega))
    have hk := h.near hm (by omega : y.natAbs ≤ M) s
    exact (s.congr (h.low k hk).2).mpr (st.down x y ho hy hyx (fun hy' => hn (h.toGrows.seen hy')))
  have hb := h.member hx ho
  have hn' : y ∉ F := fun hf => hn ((h.atEnd _).mpr (.inr hf))
  by_cases hk : k < K
  · rcases code_cases hyx.ne' e with hc | hc
    · exact (s.congr (h.low k hk).2).mpr hc
    · exact False.elim (hn' (h.sat.smaller _ hb _ hy (by omega) (s.symm.index_lt hk hc)))
  · exact False.elim (hn' (h.sat.equal _ hb _ hy hyx.le (s.symm.index_eq (not_lt.mp hk) e)))

theorem old_pair (ha : a ∈ A) (hab : u.p a < u.p b) (ho : t.Seen b)
    (hb : 0 ≤ b) (hc : 0 ≤ 2*b-a) (hbc : ¬u.p (2*b-a) < u.p b) :
    b < 2*b-a ∧ Reversed u f (2*b-a) (3*b-2*a) := by
  obtain ⟨hoa, hab'⟩ := h.toGrows.earlier ho hab
  obtain ⟨hg, hd⟩ := (st.pair a b ha hab' ho hb hc).resolve_left
    (fun h' => hbc (h.toGrows.lt h'))
  refine ⟨hg, ?_⟩
  rcases hd with hd | ⟨hn, he⟩
  · exact .inl (h.toGrows.lt hd)
  · obtain ⟨k,s⟩ := split_exists (by omega : a ≠ b)
    have hk := h.near (h.scope a hoa (.inr ha)) (h.scope b ho (.inl hb)) s
    exact h.low_reverse hn (by omega) (by omega) s.last.symm hk he

omit st in
theorem fresh_pair (hdn : ∀ x y, t.Seen x → 0 ≤ y → y < x → ¬t.Seen y → code e x < code e y)
    (ha : a ∈ A) (hab : u.p a < u.p b) (hu : u.Seen b) (hn : ¬t.Seen b)
    (hb : 0 ≤ b) (hc : 0 ≤ 2*b-a) (hbc : ¬u.p (2*b-a) < u.p b) :
    b < 2*b-a ∧ Reversed u f (2*b-a) (3*b-2*a) := by
  have hna : a ≠ b := fun he => hab.ne (congrArg u.p he)
  have hua : u.Seen a := hab.trans hu
  have hnc : ¬t.Seen (2*b-a) := by
    intro ho
    apply hbc
    rw [h.old _ ho]
    exact lt_of_lt_of_le ho (h.new _ hn)
  obtain ⟨k,s⟩ := split_exists hna
  by_cases hk : k < K
  · have hab' : code e b < code e a := by
      rcases code_cases hna e with hlt | hlt
      · have hm : -(M:ℤ) ≤ a := by
          by_cases ho : t.Seen a
          · have := h.scope a ho (.inr ha)
            omega
          · have := h.sat.nonneg _ (h.member hua ho)
            omega
        exact False.elim (hbc (h.low_prior hu hn hc (by omega)
          s.third hk ((s.order_third e).mpr hlt)))
      · exact hlt
    have hg : b < 2*b-a := by
      by_contra hg
      apply lt_asymm hab'
      by_cases ho : t.Seen a
      · exact hdn _ _ ho hb (by omega) hn
      · exact (s.congr (h.low k hk).1).mp ((h.sorted _ _ hua ho hu hn).mp hab)
    have hd : code e (3*b-2*a) < code e (2*b-a) := by
      rcases code_cases s.last.ne e with h' | h'
      · exact False.elim (lt_asymm hab' ((s.order_last e).mp h'))
      · exact h'
    exact ⟨hg, h.low_reverse hnc (by omega) (by omega) s.last.symm hk hd⟩
  · have hk' := not_lt.mp hk
    have hlt : code q a < code q b := by
      by_cases ho : t.Seen a
      · exact h.marked _ hk' _ _ ho ha s
      · exact (h.sorted _ _ hua ho hu hn).mp hab
    have hnt : 2*b-a ∉ F := fun hf => hbc
      (h.prior hu hn hf ((s.order_third _).mpr hlt))
    have hg : b < 2*b-a := by
      by_contra! hle
      exact hnt (h.sat.equal _ (h.member hu hn) _ hc hle (s.third.index_eq hk' e))
    exact ⟨hg, .inr ⟨fun hse => hnt (h.member hse hnc),
      s.last.turn (h.flip _ hk') ((s.order_last _).mpr hlt)⟩⟩

/-- All pair obligations survive, including those from external starts. -/
theorem stable : Stable A u f := by
  refine ⟨fun _ _ => h.down st, ?_⟩
  intro a b ha hab hu hb hc
  by_cases hbc : u.p (2*b-a) < u.p b
  · exact .inl hbc
  right
  by_cases ho : t.Seen b
  · exact h.old_pair st ha hab ho hb hc hbc
  · exact h.fresh_pair st.down ha hab hu ho hb hc hbc

end Step

/-- When all newly recorded values are negative, old internal pairs are
unchanged. This remains true even if the new markers are themselves active. -/
theorem Stable.markers {A : Set ℤ} {t u : Tape} {e : Preference} (st : Stable A t e)
    (g : Grows t u) (h : ∀ x, 0 ≤ x → u.Seen x → t.Seen x) : Stable A u e := by
  refine ⟨?_, ?_⟩
  · intro x y hx hy hyx hn
    exact st.down _ _ (h _ (by omega) hx) hy hyx (fun hs => hn (g.seen hs))
  · intro a b ha hab hse hb hc
    have ho := h b hb hse
    rcases st.pair a b ha (g.earlier ho hab).2 ho hb hc with h' | ⟨hg, hd⟩
    · exact .inl (g.lt h')
    refine .inr ⟨hg, ?_⟩
    rcases hd with h' | ⟨hn,he⟩
    · exact .inl (g.lt h')
    · exact .inr ⟨fun hs => hn (h _ hc hs), he⟩

theorem Stable.forces {A : Set ℤ} {t : Tape} {e : Preference} (st : Stable A t e)
    {a b : ℤ} (ha : a ∈ A) (hb : 0 ≤ b) (hc : 0 ≤ 2*b-a)
    (hab : t.p a < t.p b) (hbc : t.p b < t.p (2*b-a)) (hcd : t.p (2*b-a) < t.p (3*b-2*a)) :
    False := by
  have hs : t.Seen (2*b-a) := hcd.trans_le (t.bound _)
  have h := (st.pair a b ha hab (hbc.trans hs) hb hc).resolve_left (not_lt.mpr hbc.le)
  exact ((h.2.resolve_left (not_lt.mpr hcd.le)).1 hs)

end Erdos195.Ray

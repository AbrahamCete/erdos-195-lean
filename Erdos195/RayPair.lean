import Erdos195.Watch

/-! # One paired stage: plan the right batch first, place it second -/

namespace Erdos195.Ray

def activate (t : Tape) (A : Set ℤ) (R : ℕ) :=
  A ∪ {a : ℤ | a < 0 ∧ a.natAbs ≤ R ∧ ¬t.Seen a}

variable {A : Set ℤ} {t u v : Tape} {e f : Preference} {M K R J : ℕ} {F : Set ℤ}

theorem Watch.left (w : Watch t e A)
    (hm : t.revTape.size M) (hk : 2*M < 2^K) (hj : K ≤ J)
    (he : ∀ j, j < K → f j = dual e j)
    (h : StandardStep Set.univ t.revTape u.revTape f M J F)
    (hr : R ≤ M) (hc : ∀ z : ℤ, z < 0 → z.natAbs ≤ R → u.Seen z) :
    Between u e (nextPref f M J) (activate t A R) := by
  have g : Grows t u := by simpa using h.toGrows.revTape
  have hp (x : ℤ) (hx : 0 ≤ x) (hu : u.Seen x) : t.Seen x := by
    by_contra hn
    have := h.sat.nonneg _ (h.member ((u.seen_rev _).mpr hu)
      (fun hh => hn ((t.seen_rev _).mp hh)))
    unfold rev at this
    omega
  have ps := w.pos.markers g hp
  refine ⟨⟨ps.down, ?_⟩, h.stable (w.neg.change hm hk (fun j hl => (he j hl).symm)), fun a ha => .inl (w.active a ha), ?_, ?_, ?_⟩
  · intro a b ha hab hsb hb hg
    have ho := (g.earlier (hp b hb hsb) hab).1
    exact ps.pair a b (ha.resolve_right (fun h' => h'.2.2 ho)) hab hsb hb hg
  · intro a ha b hab hb
    rcases ha with ha | ⟨_,hr',_⟩
    · exact g.seen (w.marked _ ha _ hab hb)
    · exact hc _ hb (by omega)
  · intro a b hab hsb hb hba z hz hz'
    have ho := hp _ hb hsb
    exact g.lt (w.shield _ _ (g.earlier ho hab).2 ho hb hba z hz hz')
  · intro a ha b hab hb hg
    rcases ha with ha | ⟨_,hra,hna⟩
    · have ho := w.marked a ha b (by omega) hb
      rcases w.cross a ha b (g.earlier ho hab).2 hb hg with ht | h'
      · exact .inl (g.lt ht)
      right
      rcases h' with hd | ⟨hn,hd⟩
      · exact .inl (g.lt hd)
      · exact .inr ⟨fun hs => hn (hp _ hg hs),hd⟩
    · have hnb : ¬t.Seen b := fun ho => hna (g.earlier ho hab).1
      have hub := hc b hb (by omega)
      have hua : u.Seen a := hab.trans hub
      by_cases ho : t.Seen (2*b-a)
      · left
        rw [g.old _ ho]
        exact lt_of_lt_of_le ho (g.new _ hnb)
      refine .inr (.inr ⟨fun hs => ho (hp _ hg hs), ?_⟩)
      obtain ⟨k,s⟩ := split_exists (by omega : a ≠ b)
      have hl := s.low (lt_of_le_of_lt (by omega) hk)
      have hab' : code (dual e) (rev a) < code (dual e) (rev b) := by
        apply (s.mirror.congr (he k hl)).mp
        apply (s.mirror.same M (hl.trans_le hj) f).1.mp
        apply (h.sorted _ _ ((u.seen_rev _).mpr hua)
          (fun hh => hna ((t.seen_rev _).mp hh)) ((u.seen_rev _).mpr hub)
          (fun hh => hnb ((t.seen_rev _).mp hh))).mp
        simpa using hab
      have hba : code e b < code e a := by simpa using s.mirror.dual_lt hab'
      exact (code_cases s.last.ne e).resolve_left (fun h' =>
        lt_asymm hba ((s.order_last e).mp h'))

theorem Between.right (w : Between u e f A)
    (h : StandardStep A u v e M K F)
    (hc : ∀ a : ℤ, 0 ≤ a → v.Seen a → ∀ z, -a ≤ z → z < 0 → u.Seen z) :
    Between v (nextPref e M K) f A := by
  have g := h.toGrows
  refine ⟨h.stable w.pos, w.neg.markers g.revTape ?_, w.active,
    fun a ha b hab hb => g.seen (w.marked a ha b hab hb), ?_, ?_⟩
  · intro x hx hse
    change v.Seen (rev x) at hse
    change u.Seen (rev x)
    by_contra hn
    have := h.sat.nonneg _ (h.member hse hn)
    unfold rev at this
    omega
  · intro a b hab hsb hb hba z hz hz'
    by_cases ho : u.Seen b
    · exact g.lt (w.shield _ _ (g.earlier ho hab).2 ho hb hba z hz hz')
    · have hs := hc _ (by omega) (hab.trans hsb) z hz hz'
      rw [g.old _ hs]
      exact lt_of_lt_of_le hs (g.new _ ho)
  · intro a ha b hab hb hg
    have hob := w.marked _ ha b (by omega) hb
    obtain ⟨hoa,hab'⟩ := g.earlier hob hab
    rcases w.cross a ha b hab' hb hg with ht | hd
    · exact .inl (g.lt ht)
    right
    rcases hd with hd | ⟨hn,he⟩
    · exact .inl (g.lt hd)
    · obtain ⟨k,s⟩ := split_exists (by omega : a ≠ b)
      have hm := h.scope a hoa (.inr ha)
      have hk := h.near hm (by omega : b.natAbs ≤ M) s
      exact h.low_reverse hn (by omega) (by omega) s.last.symm hk he

/-- Observable consequences of a paired stage. In particular even an
inactive *old* negative value is covered against a new positive second
term. No condition is imposed on the old pairs of an inactive value. -/
structure Stage (t : Tape) (e : Preference) (v : Tape) (f : Preference) (R : ℕ)
    extends Grows t v where
  cover : ∀ x : ℤ, x.natAbs ≤ R → v.Seen x
  order : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → x.natAbs ≤ R → y.natAbs ≤ R →
    ¬t.Seen x → ¬t.Seen y → code e x < code e y → v.p x < v.p y
  delay : ∀ a b, a < 0 → t.Seen a → 0 ≤ b → v.Seen b → ¬t.Seen b →
    v.p a < v.p b → v.p (2*b-a) < v.p b ∨ Reversed v f (2*b-a) (3*b-2*a)

/-- The right batch is planned first at level K but added last. The left
batch uses the *future* dual key below J, where J is beyond the entire
right plan. This allows every fresh start in the target range to be
activated, with no restriction on its residue path. -/
theorem Watch.extend (w : Watch t e A)
    (hm : t.size M) (hm' : t.revTape.size M) (hr : R ≤ M) (hk : 2*M < 2^K) :
    ∃ v f, Stage t e v f R ∧ Watch v f (activate t A R) := by
  obtain ⟨P,hP,hPR⟩ := finite_batch e M K R
  obtain ⟨L,hL⟩ := finite_bound hP.finite
  let J := K + 2*(M+L) + 1
  let z := dual (nextPref e M K)
  have hj : 2*(M+L) < 2^J := lt_trans (by unfold J; omega) Nat.lt_two_pow_self
  have he (j) (hl : j < K) : z j = dual e j :=
    dual_congr (by funext r; simp [nextPref, hl])
  obtain ⟨N,hN,hNR⟩ := finite_batch z M J (M+L)
  obtain ⟨s,hs⟩ := append_batch t.revTape N hN.finite (current z M J)
  let u := s.revTape
  have hn : StandardStep Set.univ t.revTape u.revTape z M J N :=
    standard_step (by simpa [u] using hs) (fun x hx _ => hm' x hx) (by omega) hN
  have g : Grows t u := by simpa using hn.toGrows.revTape
  have hunt (x : ℤ) (hx : x < 0) (hx' : x.natAbs ≤ M+L) : u.Seen x := by
    apply (u.seen_rev _).mp
    exact (hn.atEnd _).mpr (.inr (hNR _ (by unfold rev; omega) (by unfold rev; omega)))
  have w' := w.left hm' hk (by unfold J; omega) he hn hr (fun x hx hx' => hunt x hx (by omega))
  obtain ⟨v,hv⟩ := append_batch u P hP.finite (current e M K)
  have hu (x : ℤ) (hx : u.Seen x) (hp : 0 ≤ x) : t.Seen x := by
    by_contra ho
    have := hN.nonneg _ (hn.member ((u.seen_rev _).mpr hx)
      (fun h => ho ((t.seen_rev _).mp h)))
    unfold rev at this
    omega
  have hp : StandardStep (activate t A R) u v e M K P := by
    refine standard_step hv ?_ hk hP
    intro x hx h'
    rcases h' with hx' | (ha | ha)
    · exact hm x (hu _ hx hx')
    · rcases lt_or_ge x 0 with h | h
      · exact hm x (w.marked _ ha x le_rfl h)
      · exact hm x (hu _ hx h)
    · exact ha.2.1.trans hr
  have hsc : Scope v (activate t A R) (M+L) := by
    intro x hx hx'
    rcases (hv.atEnd x).mp hx with ho | hf
    · exact (hp.scope _ ho hx').trans (by omega)
    · exact (hL _ hf).trans (by omega)
  have wb := w'.right hp (fun a ha hs' x hx hx' =>
    hunt x hx' (by have := hsc a hs' (.inl ha); omega))
  let f := dual (nextPref z M J)
  have hkey (j) (hl : j < J) : nextPref e M K j = f j := by
    have ht : nextPref z M J j = z j := hn.low j hl |>.2
    exact (congrArg (fun w : Preference => w j) (dual_dual (nextPref e M K))).symm.trans
      (dual_congr ht.symm)
  have cov (x : ℤ) (hx : x.natAbs ≤ R) : v.Seen x := by
    rcases lt_or_ge x 0 with hz | hz
    · exact hv.toGrows.seen (hunt _ hz (by omega))
    · exact (hv.atEnd _).mpr (.inr (hPR _ hz hx))
  refine ⟨v,f,⟨g.trans hv.toGrows,cov,?_,?_⟩,wb.join hsc hj hkey⟩
  · intro x y hx hy hx' hy' hnx hny hlt
    obtain ⟨k,s⟩ := split_exists (show x ≠ y from fun h => hlt.ne (congrArg (code e) h))
    have hl := hp.near (hx'.trans hr) (hy'.trans hr) s
    exact (hp.sorted _ _ (cov _ hx') (fun hh => hnx (hu _ hh hx)) (cov _ hy')
      (fun hh => hny (hu _ hh hy))).mpr ((s.same M hl e).1.mpr hlt)
  · intro a b ha hoa hb hsb hnb hab
    by_cases hc : v.p (2*b-a) < v.p b
    · exact .inl hc
    have hbig : StandardStep {x | x.natAbs ≤ M} u v e M K P := by
      refine standard_step hv ?_ hk hP
      intro x hx h'
      exact h'.elim (fun hx' => hm x (hu x hx hx')) id
    have hma := hm _ hoa
    have hmb := hsc _ hsb (.inl hb)
    right
    rcases (hbig.fresh_pair w'.pos.down hma hab hsb (fun hh => hnb (hu _ hh hb))
        hb (by omega) hc).2 with hd | ⟨hnc,hd⟩
    · exact .inl hd
    obtain ⟨k,s⟩ := split_exists (by omega : a ≠ b)
    exact .inr ⟨hnc,(s.last.symm.congr (hkey k (s.low (lt_of_le_of_lt (by omega) hj)))).mp hd⟩

end Erdos195.Ray

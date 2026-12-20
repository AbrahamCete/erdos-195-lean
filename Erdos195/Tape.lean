import Erdos195.RayBits

/-!
# Finite partial rankings with a common rank for unseen points

The finite batches in the construction are genuine finite sets, with no
computability requirement on the preferences or on their size.
-/

namespace Erdos195.Ray

structure Tape where
  p : Ranking
  n : ℕ
  bound : ∀ x, p x ≤ n
  inj : ∀ {x y}, p x < n → p x = p y → x = y

def Tape.Seen (t : Tape) (x : ℤ) := t.p x < t.n

def Tape.size (t : Tape) (M : ℕ) := ∀ x, t.Seen x → x.natAbs ≤ M

theorem finite_bound {S : Set ℤ} (h : S.Finite) :
    ∃ M : ℕ, ∀ x ∈ S, x.natAbs ≤ M := by
  classical
  exact ⟨h.toFinset.sup Int.natAbs, fun _ hx =>
    Finset.le_sup (h.mem_toFinset.mpr hx)⟩

theorem Tape.bounded (t : Tape) : ∃ M, t.size M := by
  apply finite_bound (S := {x | t.Seen x})
  exact Set.Finite.of_injOn (f := t.p) (t := Set.Iio t.n) (fun _ hx => hx)
    (fun _ hx _ _ he => t.inj hx he) (Set.finite_Iio _)

structure Grows (t u : Tape) : Prop where
  mono : t.n ≤ u.n
  old : ∀ x, t.Seen x → u.p x = t.p x
  new : ∀ x, ¬t.Seen x → t.n ≤ u.p x

namespace Grows

variable {t u v : Tape} {a b : ℤ}

theorem refl (t : Tape) : Grows t t where
  mono := le_rfl
  old _ _ := rfl
  new _ h := not_lt.mp h

theorem seen (h : Grows t u) (ha : t.Seen a) : u.Seen a := by
  unfold Tape.Seen
  rw [h.old _ ha]
  exact lt_of_lt_of_le ha h.mono

theorem earlier (h : Grows t u) (hb : t.Seen b) (hab : u.p a < u.p b) :
    t.Seen a ∧ t.p a < t.p b := by
  rw [h.old _ hb] at hab
  have ha : t.Seen a := by
    by_contra hn
    exact (h.new _ hn).not_gt (hab.trans hb)
  exact ⟨ha, by rwa [h.old _ ha] at hab⟩

theorem lt (h : Grows t u) (hab : t.p a < t.p b) : u.p a < u.p b := by
  have ha : t.Seen a := hab.trans_le (t.bound _)
  rw [h.old _ ha]
  by_cases hb : t.Seen b
  · rwa [h.old _ hb]
  · exact lt_of_lt_of_le ha (h.new _ hb)

theorem trans (h : Grows t u) (g : Grows u v) : Grows t v where
  mono := h.mono.trans g.mono
  old x hx := (g.old x (h.seen hx)).trans (h.old x hx)
  new x hx := by
    by_cases h' : u.Seen x
    · rw [g.old _ h']
      exact h.new x hx
    · exact h.mono.trans (g.new x h')

end Grows

/-- Within the newly visited set ranks agree with the given binary key. -/
structure Adds (t u : Tape) (F : Set ℤ) (e : Preference) extends Grows t u where
  atEnd : ∀ x, u.Seen x ↔ t.Seen x ∨ x ∈ F
  sorted : ∀ x y, u.Seen x → ¬t.Seen x → u.Seen y → ¬t.Seen y →
    (u.p x < u.p y ↔ code e x < code e y)

theorem append_batch (t : Tape) (F : Set ℤ) (hf : F.Finite) (e : Preference) :
    ∃ u, Adds t u F e := by
  classical
  let S := {x ∈ F | ¬t.Seen x}
  have hs : S.Finite := hf.subset (fun _ hx => hx.1)
  let L (x : ℤ) := {y ∈ S | code e y < code e x}
  have hl (x : ℤ) : (L x).Finite := hs.subset (fun _ hy => hy.1)
  have he {x : ℤ} (hx : x ∈ S) : (L x).ncard < S.ncard :=
    Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset (show L x ⊆ S from
      fun _ hy => hy.1)).mpr ⟨x,hx,fun h => lt_irrefl _ h.2⟩) hs
  have hc {x y : ℤ} (hx : x ∈ S) (hxy : code e x < code e y) :
      (L x).ncard < (L y).ncard :=
    Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset (show L x ⊆ L y from
      fun _ hz => ⟨hz.1, lt_trans hz.2 hxy⟩)).mpr
      ⟨x,⟨hx,hxy⟩,fun h => lt_irrefl _ h.2⟩) (hl y)
  let N := t.n + S.ncard
  let p x := if t.Seen x then t.p x else if x ∈ S then t.n + (L x).ncard else N
  have ho {x} (hx : t.Seen x) : p x = t.p x := by simp [p, hx]
  have hn {x} (hx : ¬t.Seen x) : t.n ≤ p x := by simp [p, hx, N]; split <;> omega
  have hp {x} (hx : x ∈ S) : p x = t.n + (L x).ncard := by simp [p, hx, hx.2]
  have ha (x) : p x < N ↔ t.Seen x ∨ x ∈ S := by
    by_cases hx : t.Seen x
    · rw [ho hx]
      exact iff_of_true (lt_of_lt_of_le hx (Nat.le_add_right _ _)) (.inl hx)
    · by_cases hm : x ∈ S
      · rw [hp hm]
        exact iff_of_true (Nat.add_lt_add_left (he hm) _) (.inr hm)
      · simp [p, hx, hm]
  have hb (x) : p x ≤ N := by
    by_cases hx : t.Seen x ∨ x ∈ S
    · exact ((ha x).mpr hx).le
    · simp [p, not_or.mp hx |>.1, not_or.mp hx |>.2]
  have hlt {x y} (hx : x ∈ S) (hy : y ∈ S) (hxy : code e x < code e y) : p x < p y := by
    rw [hp hx, hp hy]
    exact Nat.add_lt_add_left (hc hx hxy) _
  have hi {x y} (hx : p x < N) (hxy : p x = p y) : x = y := by
    have hy : p y < N := by rwa [← hxy]
    rcases (ha x).mp hx with h₁ | h₁ <;> rcases (ha y).mp hy with h₂ | h₂
    · exact t.inj h₁ (by rwa [ho h₁, ho h₂] at hxy)
    · exact False.elim ((hn h₂.2).not_gt (by rw [← hxy, ho h₁]; exact h₁))
    · exact False.elim ((hn h₁.2).not_gt (by rw [hxy, ho h₂]; exact h₂))
    · by_contra hne
      rcases code_cases hne e with h | h
      · exact (hlt h₁ h₂ h).ne hxy
      · exact (hlt h₂ h₁ h).ne hxy.symm
  refine ⟨⟨p,N,hb,hi⟩, ⟨Nat.le_add_right _ _, fun _ hx => ho hx, fun _ hx => hn hx⟩, ?_, ?_⟩
  · intro x
    change p x < N ↔ _
    rw [ha]
    simp only [S, Set.mem_ofPred_eq]
    tauto
  · intro x y hx hx' hy hy'
    have h₁ := ((ha x).mp hx).resolve_left hx'
    have h₂ := ((ha y).mp hy).resolve_left hy'
    change p x < p y ↔ _
    refine ⟨fun h => ?_, hlt h₁ h₂⟩
    rcases code_cases (show x ≠ y from fun heq => h.ne (congrArg p heq)) e with h' | h'
    · exact h'
    · exact False.elim (lt_asymm h (hlt h₂ h₁ h'))

end Erdos195.Ray

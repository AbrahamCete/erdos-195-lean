import Erdos195.Blocks

/-! # Finite and cofinal obstructions to binary-block extensions -/

namespace Erdos195

/-- Both parities have reached radius at least `R` before rank `n`. -/
def Reaches (p : Ranking) (n R : ℕ) : Prop :=
  ∀ j : ℤ, j = 0 ∨ j = 1 → ∃ x : ℤ, x % 2 = j ∧ p x < n ∧ R ≤ x.natAbs

/-- An increasing labelling of the blocks has to advance at least `k`
times on the segment. Unused labels only make this inequality easier. -/
def Costs (p : Ranking) (l n k : ℕ) : Prop :=
  ∀ f, Blocks p l n f → f l + k ≤ f (n-1)

variable {p : Ranking} {k B R l n : ℕ} {b : ℤ}

theorem Reaches.mono (h : Reaches p l R) (hln : l ≤ n) : Reaches p n R := by
  intro j hj
  obtain ⟨x, hx, ht, hr⟩ := h j hj
  exact ⟨x, hx, ht.trans_le hln, hr⟩

theorem reaches_eventually (p : Ranking) (R : ℕ) : ∃ n, Reaches p n R := by
  obtain ⟨n, hn⟩ := horizon p (2*R+1)
  exact ⟨n, fun j hj => ⟨2*(R:ℤ)+j, by omega, hn _ (by omega), by omega⟩⟩

theorem Good.pivot (hg : Good p n) (hp : Function.Injective p)
    (h : Reaches p n R) : ∃ b, Pivot p n b ∧ R ≤ b.natAbs := by
  obtain ⟨j, hj, hq⟩ : ∃ j : ℤ, (j = 0 ∨ j = 1) ∧ Quiet p n j := by
    rcases AtNodes.root hg.2 with he | ho
    · exact ⟨0, Or.inl rfl, he⟩
    · exact ⟨1, Or.inr rfl, ho⟩
  obtain ⟨x, hx, ht, hr⟩ := h j hj
  obtain ⟨b, hb, he, hm⟩ := record_exists hp ht
  exact ⟨b, ⟨hb, by rw [he, hx]; exact hq⟩, hr.trans hm⟩

/-- At the time of the quiet record the other parity already reaches
farther. In particular a pivot witnessing a new two-parity radius is new. -/
theorem Pivot.reaches (hb : Pivot p n b) (hp : Function.Injective p)
    (hc : Closed p n) (hr : Ready p B) (hB : B ≤ b.natAbs) (hR : R ≤ b.natAbs)
    (ht : p b < l) : Reaches p l R := by
  intro j hj
  by_cases he : j = b % 2
  · exact ⟨b, he.symm, ht, hR⟩
  obtain ⟨u, hu, hut, hua⟩ := hb.twice hp hc hr hB j (by omega)
  exact ⟨u, by omega, hut.trans ht, by omega⟩

/-- A finite quantitative obstruction. A good cut crossing a fresh
two-parity radius beyond the anchors needs at least `k+1` binary blocks. -/
theorem crossing_cost (hp : Function.Injective p) (hg : Good p n)
    (hr : Prepared p (k+1) B) (hB : B ≤ R)
    (h₀ : ¬ Reaches p l R) (h₁ : Reaches p n R) :
    Costs p l n k := by
  obtain ⟨b, hb, hR⟩ := hg.pivot hp h₁
  have ht : l ≤ p b := le_of_not_gt (fun hl =>
    h₀ (hb.reaches hp hg.1 hr.ready (hB.trans hR) hR hl))
  intro f hbl
  obtain ⟨y, hy, hf⟩ := hb.many_blocks hp hg hbl hr (hB.trans hR) ht
  exact hf.trans (hbl.1 (by omega))

/-- The spatial obstruction is independent of any proposed decomposition
into blocks: after reaching both parities, a good cut has a much larger
outlier. -/
theorem crossing_growth (hp : Function.Injective p) (hg : Good p n)
    (hr : Prepared p k B) (hB : B ≤ R) (h₁ : Reaches p n R) :
    ∃ y : ℤ, p y < n ∧ 6^k * R ≤ y.natAbs := by
  obtain ⟨b, hb, hR⟩ := hg.pivot hp h₁
  have hid : Blocks p 0 n id :=
    ⟨monotone_id, fun _ _ _ _ _ _ hab hbc _ _ _ => hab.trans hbc⟩
  obtain ⟨y, hy, _, hym⟩ := hb.steep hp hg hid hr (hB.trans hR) 0
    (fun _ _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
  exact ⟨y, hy, (Nat.mul_le_mul_left _ hR).trans hym⟩

/-- At arbitrarily late transitions of *any* cofinal chain of good
prefixes, an arbitrarily large number of binary blocks is necessary. -/
theorem unbounded_block_cost (hp : Function.Injective p) (s : ℕ → ℕ)
    (hco : ∀ n : ℕ, ∃ t, n ≤ s t) (hmono : Monotone s)
    (hg : ∀ t, Good p (s t)) (k start : ℕ) :
    ∃ t, start ≤ t ∧ s t < s (t+1) ∧ Costs p (s t) (s (t+1)) k := by
  classical
  obtain ⟨B, hB⟩ := prepared_exists hp (k+1)
  obtain ⟨L, hL⟩ := radius hp (s start)
  let R := B+L
  have hnot : ¬ Reaches p (s start) R := by
    intro hs
    obtain ⟨x, _, ht, hr⟩ := hs 0 (Or.inl rfl)
    exact not_le_of_gt ht (hL x (by unfold R at hr; omega))
  have hex : ∃ t, Reaches p (s (start+t)) R := by
    obtain ⟨m, hm⟩ := reaches_eventually p R
    obtain ⟨t, ht⟩ := hco m
    exact ⟨t, hm.mono (ht.trans (hmono (by omega)))⟩
  let i := Nat.find hex
  have hi : Reaches p (s (start+i)) R := Nat.find_spec hex
  have hi0 : i ≠ 0 := by
    intro he
    rw [he, Nat.add_zero] at hi
    exact hnot hi
  let t := start + (i-1)
  have heq : start+i = t+1 := by unfold t; omega
  rw [heq] at hi
  have hprev : ¬ Reaches p (s t) R := Nat.find_min hex (m := i-1) (show i-1 < i by omega)
  exact ⟨t, by unfold t; omega, lt_of_not_ge (fun h => hprev (hi.mono h)),
    crossing_cost hp (hg _) hB (by unfold R; omega) hprev hi⟩

/-- The obstruction as a forcing statement in the exact problem interface.
The tail orders and the individual binary blocks need not agree. -/
theorem unavoidable_of_bounded_blocks (f : ℕ ≃ ℤ) (s : ℕ → ℕ) (K : ℕ)
    (hco : ∀ n : ℕ, ∃ t, n ≤ s t) (hmono : Monotone s)
    (hcompat : ∀ t, Compatible f.symm (s t))
    (hblocks : ∀ t, ∃ g, Blocks f.symm (s t) (s (t+1)) g ∧
      g (s (t+1)-1) ≤ g (s t) + K) :
    HasMonotoneAP f 4 := by
  by_contra hn
  have hg (t : ℕ) : Good f.symm (s t) :=
    ⟨closed_of_fourFree f.symm.injective ((fourFree_iff f).mpr hn) _, hcompat t⟩
  obtain ⟨t, _, _, hcost⟩ := unbounded_block_cost f.symm.injective s hco hmono hg (K+1) 0
  obtain ⟨g, hbl, hnum⟩ := hblocks t
  have := hcost g hbl
  omega

end Erdos195

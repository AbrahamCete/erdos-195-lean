import Erdos195.Barrier

/-! # Long-lived incompatible pairs

Either the root has arbitrarily long runs of conflicting demands, or a
fixed child does. In the latter case the same two demands persist through
each of the constructed runs. The proof uses the opposite endpoints of
the record mirror and a pigeonhole argument on their fourth terms.
-/

namespace Erdos195

variable {p : Ranking} {k t n B : ℕ} {b h w i : ℤ}

private theorem spare (f : Fin (k+1) → ℕ) (hf : Function.Injective f)
    (ht : ∀ j, t ≤ f j) : ∃ j, t+k ≤ f j := by
  by_contra hn
  have hlt (j : Fin (k+1)) : f j < t+k := lt_of_not_ge (fun hj => hn ⟨j, hj⟩)
  let g : Fin (k+1) → Fin k := fun j => ⟨f j - t, by have := hlt j; have := ht j; omega⟩
  have hg : Function.Injective g := by
    intro x y he
    have hh : f x - t = f y - t := congrArg Fin.val he
    exact hf (by have := ht x; have := ht y; omega)
  have hc := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fin, Fintype.card_fin] at hc
  omega

theorem child_fourFree (h : FourFree p) (i : ℤ) : FourFree (child p i) := by
  unfold FourFree child
  intro a b hab hbc hcd
  have ht := h (2*a+i) (2*b+i) hab
  rw [show 2*(2*b+i)-(2*a+i) = 2*(2*b-a)+i by ring,
      show 3*(2*b+i)-2*(2*a+i) = 2*(3*b-2*a)+i by ring] at ht
  exact ht hbc hcd

/-- Among `k+1` old starts pointing at a common endpoint, at least one pair
survives `k` more insertions when both continuations start outside. -/
theorem long_exposure (hp : Function.Injective p) (h4 : FourFree p)
    (hw : p w < t)
    (hs : ∀ a : ℤ, 0 ≤ a → a ≤ 2*(k:ℤ)+1 →
      p a < p w ∧ t ≤ p (2*w-a) ∧ t ≤ p (3*w-2*a)) :
    ∃ a : ℤ, ∀ n : ℕ, t ≤ n → n ≤ t+k → Exposed p n a w := by
  let A (j : Fin (k+1)) : ℤ := 2*(j.val:ℤ) + (1 - w%2)
  have hA (j : Fin (k+1)) := hs (A j) (by unfold A; omega) (by unfold A; omega)
  let D (j : Fin (k+1)) := p (3*w-2*A j)
  have hd : Function.Injective D := by
    intro x y he
    have hx : 3*w-2*A x = 3*w-2*A y := hp he
    unfold A at hx
    apply Fin.ext
    omega
  obtain ⟨j, hj⟩ := spare D hd (fun j => (hA j).2.2)
  obtain ⟨ha, hc, _⟩ := hA j
  have hdc := (two_sided hp h4 ha (hw.trans_le hc)).2
  unfold D at hj
  exact ⟨A j, fun n hn hn' =>
    ⟨by unfold A; omega, ha, hw.trans_le hn, hn'.trans (hj.trans hdc.le), hn'.trans hj⟩⟩

/-- Both ends of the mirror force exposed pairs in the same child. -/
private theorem endpoint (hm : Mirror p b h) (hp : Function.Injective p)
    (h4 : FourFree p) (hi : i = h % 2) (hw : w = h ∨ w = 2*b-h)
    (hb : B+2*b.natAbs ≤ h.natAbs)
    (hB : 4*k+3 < B) (hprior : ∀ x y : ℤ, x.natAbs ≤ 4*k+3 → B ≤ y.natAbs → p x < p y) :
    ∃ a, ∀ u : ℕ, p b ≤ u → u ≤ p b+k → Exposed (child p i) u a (w/2) := by
  have hd := hm.diff
  have hwa : B ≤ w.natAbs := by omega
  have hwp : p w < p b := by rcases hw with rfl | rfl; exact hm.prior; exact hm.other
  have he : child p i (w/2) = p w := by
    unfold child
    congr 1
    omega
  apply long_exposure (child_inj hp i) (child_fourFree h4 i) (by rw [he]; exact hwp)
  intro x hx hx'
  have hsmall : (2*x+i).natAbs ≤ 4*k+3 := by omega
  have hcut (z : ℤ) (hz : z % 2 ≠ b % 2)
      (ho : ¬ ((h ≤ z ∧ z ≤ 2*b-h) ∨ (2*b-h ≤ z ∧ z ≤ h))) : p b ≤ p z :=
    le_of_not_gt (fun hzt => ho (hm.interval z hz hzt))
  rw [he]
  refine ⟨hprior _ _ hsmall hwa, hcut _ ?_ ?_, hcut _ ?_ ?_⟩ <;> omega

/-- The nonzero guard on the side opposite the pivot makes both endpoints
of the mirror late. -/
private theorem guard (hb : Pivot p n b) (hp : Function.Injective p)
    (hc : Closed p n) (hm : Mirror p b h) (hpos : 0 < B) (hbig : 0 < b.natAbs)
    (he : ∀ x : ℤ, x.natAbs ≤ B+1 → p x < p b) :
    B+2*b.natAbs ≤ h.natAbs := by
  obtain ⟨x, hx, hx', hxd⟩ : ∃ x : ℤ, B ≤ x.natAbs ∧ x.natAbs ≤ B+1 ∧
      x % 2 ≠ b % 2 ∧ ((0 < b ∧ x < 0) ∨ (b < 0 ∧ 0 < x)) := by
    by_cases h : 0 < b
    · by_cases e : (B:ℤ)%2 = b%2
      · exact ⟨-(B:ℤ)-1, by omega⟩
      · exact ⟨-(B:ℤ), by omega⟩
    · by_cases e : (B:ℤ)%2 = b%2
      · exact ⟨(B:ℤ)+1, by omega⟩
      · exact ⟨(B:ℤ), by omega⟩
  have hxt := hb.reflect hp hc hxd.1 (he x hx') (by omega)
  have hu := hm.cap _ (by omega) hxt
  omega

/-- `Hot` means persistent incompatibility, not simply many distinct
cuts at which a contradiction to the binary-tail criterion occurs. -/
def Hot (p : Ranking) : Prop :=
  ∀ k start : ℕ, ∃ t : ℕ, start ≤ t ∧
    ∀ n : ℕ, t ≤ n → n ≤ t+k → Conflict p n

/-- Given any length and starting horizon, a sufficiently late quiet
record in either parity forces a conflict run in the opposite child. -/
theorem pivot_run (hp : Function.Injective p) (h4 : FourFree p) (k start : ℕ) :
    ∃ R : ℕ, ∀ n b, Pivot p n b → R ≤ b.natAbs →
      start ≤ p b ∧ ∀ u : ℕ, p b ≤ u → u ≤ p b+k →
        Conflict (child p (1-b%2)) u := by
  obtain ⟨M, hM⟩ := horizon p (4*k+3)
  obtain ⟨A, hA⟩ := radius hp M
  let B := A+4*k+4
  have hB : 4*k+3 < B := by unfold B; omega
  have hprior : ∀ x y : ℤ, x.natAbs ≤ 4*k+3 → B ≤ y.natAbs → p x < p y :=
    fun x y hx hy => (hM x hx).trans_le (hA y (by unfold B at hy; omega))
  obtain ⟨T, hT⟩ := horizon p (B+1)
  obtain ⟨L, hL⟩ := radius hp (T+start)
  obtain ⟨C, hC⟩ := ready_exists hp
  refine ⟨L+C+1, ?_⟩
  intro n b hb hR
  have ht := hL b (by omega)
  have hc := closed_of_fourFree hp h4 n
  obtain ⟨h, hm⟩ := hb.mirror hp hc hC (by omega)
  have he := guard hb hp hc hm (show 0 < B by omega) (by omega)
    (fun x hx => (hT x hx).trans_le (by omega))
  have hd := hm.diff
  have hi : 1-b%2 = h%2 := by omega
  obtain ⟨a, ha⟩ := endpoint hm hp h4 hi (w := h) (Or.inl rfl) he hB hprior
  obtain ⟨c, hc'⟩ := endpoint hm hp h4 hi (w := 2*b-h) (Or.inr rfl) he hB hprior
  refine ⟨by omega, ?_⟩
  intro u hu hu'
  by_cases hh : (h/2)%2 = 0
  · exact ⟨⟨a, _, hh, ha u hu hu'⟩, ⟨c, (2*b-h)/2, by omega, hc' u hu hu'⟩⟩
  · exact ⟨⟨c, (2*b-h)/2, by omega, hc' u hu hu'⟩,
      ⟨a, h/2, by omega, ha u hu hu'⟩⟩

/-- No four-free enumeration can keep all three of the first bit nodes
compatible even with uniformly bounded outages. -/
theorem recurrent_fork (hp : Function.Injective p) (h4 : FourFree p) :
    Hot p ∨ Hot (child p 0) ∨ Hot (child p 1) := by
  classical
  by_cases h0 : Hot (child p 0)
  · exact Or.inr (Or.inl h0)
  by_cases h1 : Hot (child p 1)
  · exact Or.inr (Or.inr h1)
  left
  obtain ⟨k₀, h₀⟩ := not_forall.mp h0
  obtain ⟨s₀, hs₀⟩ := not_forall.mp h₀
  obtain ⟨k₁, h₁⟩ := not_forall.mp h1
  obtain ⟨s₁, hs₁⟩ := not_forall.mp h₁
  obtain ⟨R, hR⟩ := pivot_run hp h4 (k₀+k₁) (s₀+s₁)
  obtain ⟨m, hm⟩ := reaches_eventually p R
  intro k start
  refine ⟨start+m, by omega, ?_⟩
  intro n hn _
  have hx := hm.mono (show m ≤ n by omega)
  apply conflict_iff.mpr
  intro hq
  obtain ⟨j, hj, hjq⟩ : ∃ j : ℤ, (j = 0 ∨ j = 1) ∧ Quiet p n j := by
    rcases hq with hq | hq
    · exact ⟨0, Or.inl rfl, hq⟩
    · exact ⟨1, Or.inr rfl, hq⟩
  obtain ⟨x, hxr, hxt, hxa⟩ := hx j hj
  obtain ⟨b, hb, hbr, hba⟩ := record_exists hp hxt
  obtain ⟨ht, hconf⟩ := hR n b ⟨hb, by rw [hbr, hxr]; exact hjq⟩ (hxa.trans hba)
  rcases (show 1-b%2 = 0 ∨ 1-b%2 = 1 by omega) with he | he
  · rw [he] at hconf
    exact hs₀ ⟨p b, by omega, fun u hu hu' => hconf u hu (by omega)⟩
  · rw [he] at hconf
    exact hs₁ ⟨p b, by omega, fun u hu hu' => hconf u hu (by omega)⟩

/-- At every dyadic node, that node or one of its two children witnesses
arbitrarily long runs. The cut positions here are the original ranks. -/
theorem fork_at_every_node (hp : Function.Injective p) (h4 : FourFree p) (k : ℕ) (r : ℤ) :
    Hot (zoom p k r) ∨ Hot (child (zoom p k r) 0) ∨ Hot (child (zoom p k r) 1) := by
  apply recurrent_fork (zoom_inj hp k r)
  intro x y hab hbc hcd
  have hc := (closed_of_fourFree hp h4
    (zoom p k r (2*y-x)+1)).zoom k r x y hab hbc (Nat.lt_succ_self _)
  exact lt_asymm hcd hc

theorem long_incompatible_runs (f : ℕ ≃ ℤ) (hf : ¬ HasMonotoneAP f 4)
    (k start : ℕ) : ∃ t : ℕ, start ≤ t ∧
      ∀ n : ℕ, t ≤ n → n ≤ t+k → ¬ Compatible f.symm n := by
  rcases recurrent_fork f.symm.injective ((fourFree_iff f).mpr hf) with h | h | h
  · obtain ⟨t, ht, hc⟩ := h k start
    exact ⟨t, ht, fun n hn hn' hq => conflict_iff.mp (hc n hn hn') (AtNodes.root hq)⟩
  · obtain ⟨t, ht, hc⟩ := h k start
    exact ⟨t, ht, fun n hn hn' hq =>
      conflict_iff.mp (hc n hn hn') (AtNodes.root (AtNodes.descend hq 0))⟩
  · obtain ⟨t, ht, hc⟩ := h k start
    exact ⟨t, ht, fun n hn hn' hq =>
      conflict_iff.mp (hc n hn hn') (AtNodes.root (AtNodes.descend hq 1))⟩

end Erdos195

import Erdos195.SwitchPulse

/-!
# The independent-phase upper bound

An asymmetric rectangle returns after two levels in a separated node.
In an interleaved node either the two expanding children coincide, or
one of them must be separated. No global tail is assumed.
-/

namespace Erdos195.Switch

variable {p : Ranking} {N M : ℕ} {a b f g i : ℤ}

def Box (p : Ranking) (N M : ℕ) : Prop :=
  ∀ x, p x < N → x.natAbs ≤ M

theorem Box.down (h : Box p N M) (hi : i = 0 ∨ i = 1) :
    Box (child p i) N (M/2+1) := by
  intro x hx
  have H := h _ hx
  unfold child at hx
  change (2*x+i).natAbs ≤ M at H
  omega

theorem Box.mirror (h : Box p N M) : Box (back p) N (M+1) := by
  intro x hx
  have H := h (-1-x) hx
  omega

theorem Box.weaken (h : Box p N M) {L} (hl : M ≤ L) : Box p N L :=
  fun x hx => (h x hx).trans hl

namespace Loose

/-- Left and right widths (14,4) force (28,2) in one child. -/
theorem wing (w : Loose p N) (z : Zone p N 14 4) :
    ∃ i, (i = 0 ∨ i = 1) ∧ Zone (child p i) N 28 2 := by
  obtain ⟨f,h⟩ := w.2.root.run (.inr (z.mirror.trim (by decide) (by decide)))
  have hf := h.bit
  have hp := (w.mirror.down h.slow).middle
    ((z.mirror.down h.slow).trim (by omega) (by omega))
  have hz : Zone (child (back p) f) N 2 28 :=
    ((z.mirror.down hf).join (h.amplify hp (v := 28) (by omega)) (by omega)
      le_rfl).trim (by omega) le_rfl
  refine ⟨1-f, h.slow, ?_⟩
  have hm := hz.mirror
  rwa [back_child, back_back] at hm

/-- With the negatives first, the small positive side forces payment
in the positive fast child of every negative point of that child. -/
theorem returnStep (w : Loose p N) (z : Zone p N 28 2) (hs : Apart p N) :
    ∃ i, (i = 0 ∨ i = 1) ∧ Zone (child p i) N 14 4 := by
  obtain ⟨f,h⟩ := w.1.root.run (.inl (z.trim (by decide) (by decide)))
  have hf := h.bit
  have hz := h.charge hs (z (1-f) (by omega) (by omega))
    ((z.down hf).trim (u := 14) (by omega) (by omega))
  exact ⟨f,hf,hz.trim le_rfl (by decide)⟩

/-- Arbitrarily large outliers cannot terminate the two-level return. -/
theorem blocked (w : Loose p N) (hp : Box p N M)
    (hs : Apart p N) (z : Zone p N 14 4) : False := by
  induction M using Nat.strong_induction_on generalizing p with
  | h M ih =>
    obtain ⟨i,hi,hu⟩ := w.wing z
    obtain ⟨j,hj,hv⟩ := (w.down hi).returnStep hu (hs.down hi)
    have hM := hp (-14) (z _ (by decide) (by decide))
    exact ih ((M/2+1)/2+1) (by omega) ((w.down hi).down hj)
      ((hp.down hi).down hj) ((hs.down hi).down hj) hv

theorem shorter (w : Loose p N) (hp : Box p N M)
    (hs : Apart p N) (z : Zone p N 11 8) : False := by
  obtain ⟨f,h⟩ := w.2.root.run (.inr (z.mirror.trim (by decide) (by decide)))
  have hf := h.bit
  have hz := (w.mirror.boost z.mirror h (by decide) (by decide)
    (v := 14) (.inr ⟨.inr le_rfl, le_rfl⟩)).mirror
  rw [back_child,back_back] at hz
  exact (w.down h.slow).blocked (hp.down h.slow) (hs.down h.slow)
    (hz.trim le_rfl (by omega))

/-- If the fast negative child is separated, large demands are
impossible irrespective of the priority on the other ray. -/
theorem oneExit (w : Loose p N) (hp : Box p N M)
    (z : Zone p N a b) (h : Lane (back p) N f) (ha : 10 ≤ a) (hb : 10 ≤ b)
    (hs : Apart (child p (1-f)) N) : a ≤ 9 ∨ a = 10 ∧ b ≤ 14 := by
  by_contra hn
  have hf := h.bit
  by_cases hh : f = 0 ∨ 11 ≤ a
  · have hz := (w.mirror.boost z.mirror h (by omega) ha (v := 14)
      (.inr ⟨hh, le_rfl⟩)).mirror
    rw [back_child,back_back] at hz
    exact (w.down h.slow).blocked (hp.down h.slow) hs (hz.trim le_rfl (by omega))
  · have hz := (w.mirror.boost z.mirror h (by omega) ha (v := 12) (.inl le_rfl)).mirror
    rw [back_child,back_back] at hz
    exact (w.down h.slow).shorter (hp.down h.slow) hs (hz.trim (by decide) (by omega))

end Loose

/-- With opposite raw priorities, arbitrary interleaving still leaves
one child separated. Failure on both sides would give a time cycle. -/
theorem split (hp : Sorted p N f) (hn : Sorted (back p) N f)
    (hf : f = 0 ∨ f = 1) :
    Apart (child p (1-f)) N ∨ Apart (child (back p) (1-f)) N := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := h
  unfold Apart at h₁ h₂
  push Not at h₁ h₂
  obtain ⟨x,y,hx,hy,hx',hy',hxy⟩ := h₁
  obtain ⟨u,v,hu,hv,hu',hv',huv⟩ := h₂
  unfold child at hx' hy' hxy hu' hv' huv
  unfold back at hu' hv' huv
  have H := hp (-1-(2*u+(1-f))) (2*y+(1-f)) (by omega) (by omega)
    (by omega) (by omega) hu' hy'
  have K := hn (-1-(2*x+(1-f))) (2*v+(1-f)) (by omega) (by omega)
    (by omega) (by omega) (by unfold back; rw [show -1 - (-1-(2*x+(1-f))) = 2*x+(1-f) by omega]; exact hx') hv'
  unfold back at K
  rw [show -1 - (-1-(2*x+(1-f))) = 2*x+(1-f) by omega] at K
  omega

/-- A bound for the old support is sufficient. There is no assumption
of closure, nor even of injectivity. -/
theorem limit (w : Loose p N) (hp : Box p N M) (z : Zone p N a b) : Fits a b := by
  induction M using Nat.strong_induction_on generalizing p a b with
  | h M ih =>
    by_contra hn
    unfold Fits at hn
    have ha : 10 ≤ a := by omega
    have hb : 10 ≤ b := by omega
    obtain ⟨f,hf,hf'⟩ := w.1.root.lock (z.trim ha hb)
    obtain ⟨g,hg,hg'⟩ := w.2.root.lock (z.mirror.trim hb ha)
    by_cases he : f = g
    · subst g
      rcases split hf' hg' hf.bit with hs | hs
      · have := w.oneExit hp z hg ha hb hs
        omega
      · have hh := w.mirror
        have hLane : Lane (back (back p)) N f := by rwa [back_back]
        have := hh.oneExit hp.mirror z.mirror hLane hb ha hs
        omega
    · have h₁ := hf.bit
      have h₂ := hg.bit
      have u := w.boost z hf (by omega) hb (v := 12) (.inl le_rfl)
      have v := (w.mirror.boost z.mirror hg (by omega) ha (v := 12) (.inl le_rfl)).mirror
      rw [back_child,back_back,show 1-g = f by omega] at v
      have hz := v.join u (by omega) (by omega)
      have hM := hp (-10) (z _ (by omega) (by omega))
      have H := ih (M/2+1) (by omega) (w.down h₁) (hp.down h₁) hz
      unfold Fits at H
      omega

theorem upper (w : Loose p N) (hp : Function.Injective p) (z : Zone p N a b) :
    Fits a b := by
  have he : {x | p x < N}.Finite :=
    Set.Finite.of_injOn (f := p) (t := Set.Iio N) (fun _ hx => hx)
      hp.injOn (Set.finite_Iio _)
  obtain ⟨M,hM⟩ := Ray.finite_bound he
  exact limit w (M := M) hM z

end Erdos195.Switch

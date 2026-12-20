import Erdos195.Interlace

/-!
# An opposite node is impossible in a rich view

One exceptional swap per sign translates into just two exceptional
ordered pairs. In a coarse lattice there are at most three old points
of either parity, so no interlacing argument is needed there.
-/

namespace Erdos195

variable {p : Ranking} {n : ℕ} {R : RelationZ} {M : ℤ}

theorem Lab.closed (w : Lab p n R M) (hp : Function.Injective p) : Closed p n := by
  intro a b hab hbc hc
  by_contra! hcd
  have he : p (2*b-a) ≠ p (3*b-2*a) := hp.ne (by
    intro he
    exact (ne_of_lt hab) (congrArg p (by omega)))
  have ha := w.bounded a (by omega)
  have hb := w.bounded b (by omega)
  unfold InBox at ha hb
  exact w.order.free a b (by unfold InBox; omega) (by unfold InBox; omega)
    (w.order.agree _ _ (by omega) hab) (w.order.agree _ _ (by omega) hbc)
    (w.order.agree _ _ hc (by omega))

namespace Cascade.Beam

variable {s : Beam} {e f g a b : ℤ}

theorem Sound.extent (h : s.Sound p n) (w : Lab p n R M) (ha : a ∈ s.S) :
    -M ≤ s.u a ∧ s.u a ≤ M := w.bounded _ ((h.old _).mp ha)

theorem Sound.shadow (h : s.Sound p n) (w : Lab p n R M) (he : e = 1 ∨ e = -1)
    (ha : a ∈ s.S) (hb : b ∈ s.S) (hab : p (s.u a) < p (s.u b))
    (hf : a%2 = f) (hg : b%2 ≠ f)
    (hc : 2*b-a ∉ s.S) (hd : 3*b-2*a ∉ s.S)
    (hs : 0 < e*s.u (2*b-a)) (hstep : e*s.u a < e*s.u b) :
    s.Shadow R M e f (2*b-a) (3*b-2*a) := by
  have ha' := h.extent w ha
  have hb' := h.extent w hb
  have hx := s.third a b
  have hy := s.fourth a b
  refine ⟨hc,hd,hs,by rcases he with rfl | rfl <;> omega,
    by rcases he with rfl | rfl <;> omega,by omega,by omega,?_⟩
  have hu : n ≤ p (2*s.u b-s.u a) := by
    rw [← hx]
    exact le_of_not_gt (fun hm => hc ((h.old _).mpr hm))
  have hlt : s.u a ≠ s.u b := h.inj.ne (by omega)
  rw [hx,hy]
  exact (w.order.flip (by omega)).mpr
    (w.order.free _ _ (by unfold InBox; omega) (by unfold InBox; omega)
      (w.order.agree _ _ ((h.old _).mp ha) hab)
      (w.order.agree _ _ ((h.old _).mp hb) (((h.old _).mp hb).trans_le hu)))

theorem two (x y : ℤ) : ({x,y} : Finset ℤ).card ≤ 3 := by
  have := Finset.card_insert_le x ({y} : Finset ℤ)
  simpa only [Finset.card_singleton] using this.trans (by simp)

theorem three (x y z : ℤ) : ({x,y,z} : Finset ℤ).card ≤ 3 := by
  have := Finset.card_insert_le x ({y,z} : Finset ℤ)
  have := Finset.card_insert_le y ({z} : Finset ℤ)
  rw [Finset.card_singleton] at this
  omega

theorem Sound.block (h : s.Sound p n) (w : Lab p n R M) (hp : Function.Injective p)
    (hf : s.Signal R M 1 f) (hg : s.Signal R M (-1) g) (hne : f ≠ g) : s.Block := by
  obtain ⟨x,y,hpos⟩ := Signal.exception h w (.inl rfl) hf
  obtain ⟨u,v,hneg⟩ := Signal.exception h w (.inr rfl) hg
  refine ⟨f,{3*x-2*y,2*u-v},{2*x-y,3*u-2*v},hf.lo,hf.hi,two _ _,two _ _,?_⟩
  intro a b ha hb hfa hfb hl hr h₁ h₂ h₃ h₄
  have := hf.lo
  have := hf.hi
  have := hg.lo
  have := hg.hi
  have := s.third a b
  have := s.third b a
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rcases lt_or_gt_of_ne (hp.ne (h.inj.ne (by omega : a ≠ b))) with hab | hba
  · have := hpos _ _ (h.shadow w (.inl rfl) ha hb hab hfa hfb h₁ h₂ (by omega) (by omega))
    omega
  · have := hneg _ _ (h.shadow w (.inr rfl) hb ha hba (by omega) (by omega)
      h₃ h₄ (by omega) (by omega))
    omega

theorem Sound.coarse (h : s.Sound p n) (w : Lab p n R M) (hs : ¬ s.Fine M) :
    s.Block := by
  obtain ⟨c,d,hd,hu⟩ := h.slope
  have hd' : M < 3*d := lt_of_not_ge (fun hm => hs ⟨c,d,hd,hm,hu⟩)
  by_cases hem : s.S.Nonempty
  · obtain ⟨x,hx⟩ := hem
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image s.finite.toFinset id
      ⟨x,s.finite.mem_toFinset.mpr hx⟩
    have him := h.extent w (s.finite.mem_toFinset.mp hi)
    have rng (a : ℤ) (ha : a ∈ s.S) : i ≤ a ∧ a ≤ i+5 := by
      refine ⟨hmin _ (s.finite.mem_toFinset.mpr ha),?_⟩
      by_contra! hbad
      have := h.extent w ha
      rw [hu] at him this
      have := mul_le_mul_of_nonneg_left (show i+6 ≤ a by omega) hd.le
      rw [mul_add] at this
      omega
    refine ⟨i%2,{i,i+2,i+4},{i+1,i+3,i+5},by omega,by omega,three _ _ _,three _ _ _,?_⟩
    intro a b ha hb hfa hfb _ _ _ _ _ _
    have := rng _ ha
    have := rng _ hb
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  · exact ⟨0,∅,∅,by decide,by decide,by simp,by simp,
      fun _ _ ha => (hem ⟨_,ha⟩).elim⟩

theorem Sound.opposite (h : s.Sound p n) (w : Lab p n R M) (hp : Function.Injective p)
    (hsep : ¬ s.Interlaces R M) : s.Opposite := by
  intro k r
  have ht := h.seen k r
  by_cases hs : (s.seen k r).Fine M
  · obtain ⟨f,hf⟩ := ht.signal w (.inl rfl)
    obtain ⟨g,hg⟩ := ht.signal w (.inr rfl)
    by_cases hfg : f = g
    · subst g
      exact (hsep (Fine.mixed ht w hs hf hg).up).elim
    · exact ht.block w hp hf hg hfg
  · exact ht.coarse w hs

/-- At every sufficiently populated node the two priorities coincide. -/
theorem Sound.aligned (h : s.Sound p n) (w : Lab p n R M) (hp : Function.Injective p)
    {T : ℕ} (hl : s.Low T 15) (hh : s.High T 15) :
    ∃ f, s.Signal R M 1 f ∧ s.Signal R M (-1) f := by
  obtain ⟨f,hf⟩ := h.signal w (.inl rfl)
  obtain ⟨g,hg⟩ := h.signal w (.inr rfl)
  by_cases hfg : f = g
  · exact ⟨f,hf,hfg.symm ▸ hg⟩
  · obtain ⟨j,hj⟩ := Signal.split h w hf hg hfg
    exact ((h.seen 1 j).opposite w hp hj |>.barren
      (hl.seen _ (by decide)) (hh.seen _ (by decide))).elim

end Cascade.Beam
end Erdos195

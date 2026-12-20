import Erdos195.Shadows

/-!
# Interlacing across the origin

If both rays favour the same bit, crossing fours force the preferred
child on either side to precede the other child on the opposite side.
If preferences differ, the two children cannot both interlace. The
samples here all lie just beyond the old interval.
-/

namespace Erdos195.Cascade.Beam

variable {s : Beam} {p : Ranking} {n : ℕ} {R : RelationZ} {M e f g x y : ℤ}

def Near (M u : ℤ) := M < u ∧ 3*u ≤ 5*M

def Fine (s : Beam) (M : ℤ) : Prop :=
  ∃ c d : ℤ, 0 < d ∧ 3*d ≤ M ∧ ∀ x, s.u x = c+d*x

def Interlaces (s : Beam) (R : RelationZ) (M : ℤ) : Prop :=
  (∃ x y, Near M (s.u x) ∧ Near M (-s.u y) ∧ R (s.u x) (s.u y)) ∧
  (∃ x y, Near M (s.u x) ∧ Near M (-s.u y) ∧ R (s.u y) (s.u x))

theorem Interlaces.up {k r} (h : (s.seen k r).Interlaces R M) : s.Interlaces R M := by
  obtain ⟨⟨a,b,ha,hb,h₁⟩,⟨c,d,hc,hd,h₂⟩⟩ := h
  exact ⟨⟨2^k*a+r,2^k*b+r,ha,hb,h₁⟩,⟨2^k*c+r,2^k*d+r,hc,hd,h₂⟩⟩

theorem Sound.out (h : s.Sound p n) (w : Lab p n R M) (he : e = 1 ∨ e = -1)
    (hx : M < e*s.u x) : x ∉ s.S :=
  fun hm => not_lt_of_ge (w.new he _ hx) ((h.old x).mp hm)

theorem Signal.near (h : s.Sound p n) (w : Lab p n R M) (he : e = 1 ∨ e = -1)
    (hf : s.Signal R M e f) (hx : Near M (e*s.u x)) (hy : Near M (e*s.u y))
    (hxf : x%2 = f) (hyf : y%2 ≠ f) : R (s.u x) (s.u y) := by
  have hn := h.inj.ne (by omega : x ≠ y)
  have := w.pos
  have hx' := h.out w he hx.1
  have hy' := h.out w he hy.1
  unfold Near at hx hy
  rcases lt_or_gt_of_ne (show e*s.u x ≠ e*s.u y by rcases he with rfl | rfl <;> omega)
      with hl | hl
  · exact (hf.inspect x y hx' ⟨by omega,hl,by omega,.inr (by omega)⟩ (by omega)).mpr hxf
  · exact (w.order.total hn).resolve_right (fun hr =>
      hyf ((hf.inspect y x hy' ⟨by omega,hl,by omega,.inr (by omega)⟩ (by omega)).mp hr))

theorem Signal.cross (h : s.Sound p n) (w : Lab p n R M) (he : e = 1 ∨ e = -1)
    (hf : s.Signal R M e f) (hg : s.Signal R M (-e) f)
    (hx : Near M (e*s.u x)) (hy : Near M (-e*s.u y))
    (hxf : x%2 = f) (hyf : y%2 ≠ f) : R (s.u x) (s.u y) := by
  have hn := h.inj.ne (by omega : x ≠ y)
  have := w.pos
  have hx' := h.out w he hx.1
  have hy' := h.out w (e := -e) (by omega) hy.1
  unfold Near at hx hy
  have hj : R (s.u x) (2*s.u x-s.u y) := by
    rw [← s.third]
    refine (hf.inspect _ _ hx' ?_ (by omega)).mpr hxf
    rw [s.third]
    unfold Lit
    rcases he with rfl | rfl <;> omega
  have hi : R (2*s.u y-s.u x) (s.u y) := by
    rw [← s.third]
    apply (w.order.flip (h.inj.ne (by omega : y ≠ 2*y-x))).mpr
    intro hr
    refine hyf ((hg.inspect _ _ hy' ?_ (by omega)).mp hr)
    rw [s.third]
    unfold Lit
    rcases he with rfl | rfl <;> omega
  apply (w.order.total hn).resolve_right
  intro hr
  have ht := w.order.free (2*s.u y-s.u x) (s.u y)
    (by unfold InBox; rcases he with rfl | rfl <;> omega)
    (by unfold InBox; rcases he with rfl | rfl <;> omega) hi
  rw [show 2*s.u y-(2*s.u y-s.u x) = s.u x by ring,
      show 3*s.u y-2*(2*s.u y-s.u x) = 2*s.u x-s.u y by ring] at ht
  exact ht hr hj

theorem Fine.mixed (h : s.Sound p n) (w : Lab p n R M) (hs : s.Fine M)
    (hf : s.Signal R M 1 f) (hg : s.Signal R M (-1) f) : s.Interlaces R M := by
  obtain ⟨c,d,hd,hd',hu⟩ := hs
  have get (e : ℤ) (he : e = 1 ∨ e = -1) (j : ℤ) :
      ∃ z, z%2 = j%2 ∧ Near M (e*s.u z) := by
    obtain ⟨z,hz,hz',hz''⟩ := reach he M c d j hd hu
    exact ⟨z,hz,hz',by omega⟩
  have := hf.lo
  have := hf.hi
  obtain ⟨a,ha,ha'⟩ := get 1 (.inl rfl) f
  obtain ⟨b,hb,hb'⟩ := get (-1) (.inr rfl) (1-f)
  obtain ⟨u,hu,hu'⟩ := get (-1) (.inr rfl) f
  obtain ⟨v,hv,hv'⟩ := get 1 (.inl rfl) (1-f)
  refine ⟨⟨a,b,by simpa using ha',by simpa using hb',?_⟩,
    ⟨v,u,by simpa using hv',by simpa using hu',?_⟩⟩
  · exact Signal.cross h w (.inl rfl) hf hg ha' hb' (by omega) (by omega)
  · exact Signal.cross h w (.inr rfl) hg (by simpa using hf) hu'
      (by simpa using hv') (by omega) (by omega)

theorem Signal.split (h : s.Sound p n) (w : Lab p n R M)
    (hf : s.Signal R M 1 f) (hg : s.Signal R M (-1) g) (hne : f ≠ g) :
    ∃ j, ¬ (s.seen 1 j).Interlaces R M := by
  by_contra! hmix
  obtain ⟨a,b,ha,hb,h₁⟩ := (hmix f).2
  obtain ⟨x,y,hx,hy,h₂⟩ := (hmix g).1
  have := hf.lo
  have := hf.hi
  have := hg.lo
  have := hg.hi
  have hh : R ((s.seen 1 f).u a) ((s.seen 1 g).u x) :=
    Signal.near h w (.inl rfl) hf (x := 2^1*a+f) (y := 2^1*x+g)
      (by rw [one_mul]; exact ha) (by rw [one_mul]; exact hx)
      (by rw [pow_one]; omega) (by rw [pow_one]; omega)
  have hl : R ((s.seen 1 g).u y) ((s.seen 1 f).u b) :=
    Signal.near h w (.inr rfl) hg (x := 2^1*y+g) (y := 2^1*b+f)
      (by rw [neg_one_mul]; exact hy) (by rw [neg_one_mul]; exact hb)
      (by rw [pow_one]; omega) (by rw [pow_one]; omega)
  exact w.order.asymm h₁ (w.order.trans hh (w.order.trans h₂ hl))

end Erdos195.Cascade.Beam

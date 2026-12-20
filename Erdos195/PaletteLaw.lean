import Erdos195.PaletteObstruction
import Erdos195.PaletteRealize

/-!
# Classification of periodic speed palettes on a ray

The same finite dyadic test answers an eventual comparison question
for two families with bounded anchors, and an arbitrary-speed question
with no exceptions. The beacon ranks in the test can be periodic too.
-/

namespace Erdos195.Palette

variable {p : ℕ → ℕ} {f : ℤ → ℕ} {m : ℤ} {k n : ℕ}

private theorem exact_lt (g : Priority f id p)
    {x y : ℤ} (hx : 0 ≤ x) (hy : x < y) (hf : f x < f y) :
    stamp p x < stamp p y := by
  apply g
  · change x.toNat ≤ y.toNat
    omega
  rwa [Int.toNat_of_nonneg hx,Int.toNat_of_nonneg (hx.trans hy.le)]

theorem Priority.probes (g : Priority f id p) (m : ℤ) : Probes f p m := by
  refine ⟨0,fun b a hb ha he => ⟨fun _ hf => ?_,fun _ hf => ?_⟩⟩
  · exact exact_lt g (by omega) (by omega) hf
  exact exact_lt g (by omega) (by omega) hf

theorem Priority.test (g : Priority f id p) (hi : Function.Injective p)
    (h : Escape.Forward p) (hm : 0 < m) (hp : Period m f) :
    ∃ t, Period m t ∧ Controls f t := by
  apply reflection (w := 0) hi h hm hp
  · rintro ⟨c,a,ha,_,he⟩
    obtain ⟨b,_,hb,hc,hf,ht⟩ := he 0 le_rfl
    simp only [Nat.cast_zero,mul_zero,add_zero] at hb hc
    exact (exact_lt g (by omega) (by omega) hf).not_ge ht.le
  rintro ⟨b,a,ha,_,_,he⟩
  obtain ⟨c,d,hb,hc,hd,hf,ht⟩ := he 0 le_rfl
  simp only [Nat.cast_zero,mul_zero,add_zero] at hb hc
  exact (exact_lt g (by omega) (by omega) hf).not_ge ht.le

/-- Finite test. The directing ranks need not be injective. -/
theorem test_iff (hp : Period (modulus k n) f) :
    Binary k f ↔ ∃ t, Period (modulus k n) t ∧ Controls f t := by
  refine ⟨fun h => ?_,fun ⟨_,_,ht⟩ => ht.binary k n hp⟩
  obtain ⟨z,hz,g⟩ := h.realize id
  exact g.test z.symm.injective hz.1 (modulus_pos k n) hp

/-- The weaker direction needs only the forward exclusion and tests
with anchors below twice the period, sufficiently far along the ray. -/
theorem probes_iff (hp : Period (modulus k n) f) :
    Binary k f ↔ ∃ p, Function.Injective p ∧ Escape.Forward p ∧
      Probes f p (modulus k n) := by
  refine ⟨fun h => ?_,fun ⟨_,hi,h,g⟩ => g.binary hi h hp⟩
  obtain ⟨z,hz,g⟩ := h.realize id
  exact ⟨_,z.symm.injective,hz.1,g.probes _⟩

/-- The stronger direction realizes every prescribed comparison budget
without a single exception and also excludes all descending triples. -/
theorem priority_iff (hp : Period (modulus k n) f) :
    Binary k f ↔ ∀ H : ℕ → ℕ, ∃ z : ℕ ≃ ℕ, Safe z.symm ∧ Priority f H z.symm := by
  refine ⟨fun h => h.realize,fun g => ?_⟩
  obtain ⟨z,hz,he⟩ := g id
  exact (probes_iff hp).mpr ⟨_,z.symm.injective,hz.1,he.probes _⟩

/-- Both signs and arbitrary starting points are allowed on the full
line. The alternative may depend on the ray. -/
theorem lattice {q : ℤ → ℕ} (hi : Function.Injective q) (h : FourFree q)
    (r d : ℤ) (hd : d ≠ 0) (hp : Period (modulus k n) f) (hg : ¬ Binary k f) :
    let p : ℕ → ℕ := fun x => q (r+d*x)
    (∀ w, Half f p (modulus k n) w) ∨ (∀ w, Third f p (modulus k n) w) := by
  let p : ℕ → ℕ := fun x => q (r+d*x)
  have he : Function.Injective p := by
    intro x y heq
    have hu : d*(x:ℤ) = d*y := add_left_cancel (hi heq)
    exact_mod_cast mul_left_cancel₀ hd hu
  have hw : Escape.Forward p := by
    intro a t _ h₁ h₂ h₃
    unfold p at h₂ h₃
    apply h (r+d*a) (r+d*(↑(a+t:ℕ):ℤ)) h₁
    · convert h₂ using 2
      push_cast
      ring
    convert h₃ using 1
    all_goals push_cast; congr 1; ring
  exact packets he hw hp hg

end Erdos195.Palette

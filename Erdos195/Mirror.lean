import Erdos195.Prefix

/-!
# The record mirror

A pivot `b` is a record of its parity with no live pair pointing to that
parity. The other parity *before b* has two extreme points symmetric about
`b`. This is a local statement about a finite cut. No symmetry of the
other interior points, or of any of the later terms, is assumed.
-/

namespace Erdos195

variable {p : Ranking} {n B : ℕ} {a b h : ℤ}

theorem Pivot.reflect (hb : Pivot p n b) (hp : Function.Injective p)
    (hc : Closed p n) (ha : a % 2 ≠ b % 2) (hab : p a < p b)
    (hfar : b.natAbs < (3*b-2*a).natAbs) : p (2*b-a) < p b := by
  rcases resolve_pair hp hc hb.2 ha hab hb.1.1 with h | h
  · exact h
  · exact False.elim (not_le_of_gt hfar (hb.1.2 _ (by omega) h))

/-- The nonzero representative of any residue modulo four on the side
opposite to `b`. -/
theorem small_opposite (b r : ℤ) :
    ∃ x : ℤ, x % 4 = r % 4 ∧ x.natAbs ≤ 4 ∧
      (0 < b → x < 0) ∧ (b < 0 → 0 < x) := by
  by_cases hb : 0 < b
  · exact ⟨r % 4 - 4, by omega⟩
  · exact ⟨(r-1) % 4 + 1, by omega⟩

/-- Each of the two grandchildren of the other parity already reaches
strictly past twice the radius of the record. -/
theorem Pivot.twice (hb : Pivot p n b) (hp : Function.Injective p) (hc : Closed p n)
    (hr : Ready p B) (hB : B ≤ b.natAbs) (r : ℤ) (hrb : r % 2 ≠ b % 2) :
    ∃ x : ℤ, x % 4 = r % 4 ∧ p x < p b ∧ 2*b.natAbs < x.natAbs := by
  obtain ⟨a, ha, has, hn, hpos⟩ := small_opposite b (2*b-r)
  have := hr.1
  have hfar : b.natAbs < (3*b-2*a).natAbs := by omega
  have hm := hb.reflect hp hc (a := a) (by omega) (hr.2 a b has hB) hfar
  exact ⟨2*b-a, by omega, hm, by omega⟩

/-- `h` is the larger-in-modulus endpoint; the other is `2*b-h`.
They are in opposite children of the class complementary to `b`. -/
structure Mirror (p : Ranking) (b h : ℤ) : Prop where
  diff : h % 2 ≠ b % 2
  prior : p h < p b
  large : 2*b.natAbs < h.natAbs
  cap : ∀ y : ℤ, y % 2 ≠ b % 2 → p y < p b → y.natAbs ≤ h.natAbs
  other : p (2*b-h) < p b
  interval : ∀ y : ℤ, y % 2 ≠ b % 2 → p y < p b →
    (h ≤ y ∧ y ≤ 2*b-h) ∨ (2*b-h ≤ y ∧ y ≤ h)

theorem Pivot.mirror (hb : Pivot p n b) (hp : Function.Injective p) (hc : Closed p n)
    (hr : Ready p B) (hB : B ≤ b.natAbs) : ∃ h, Mirror p b h := by
  obtain ⟨u, hu, hut, hu2⟩ := hb.twice hp hc hr hB (b+1) (by omega)
  obtain ⟨h, ⟨ht, hd⟩, hmax⟩ :=
    max_abs hp (p b) (fun y => y % 2 ≠ b % 2) ⟨u, hut, by omega⟩
  have hh : 2*b.natAbs < h.natAbs := hu2.trans_le (hmax u hut (by omega))
  have hl := hb.reflect hp hc hd ht (by omega)
  have hlo := hmax _ hl (by omega)
  have := hr.1
  refine ⟨h, hd, ht, hh, fun y hy hyb => hmax y hyb hy, hl, ?_⟩
  intro y hyd hyt
  have hy := hmax y hyt hyd
  by_contra hout
  have hyt' := hb.reflect hp hc hyd hyt (by omega)
  have hy' := hmax _ hyt' (by omega)
  omega

/-- The child carrying either residue contains a point of magnitude at
least half the preceding radius. -/
theorem Mirror.half (hm : Mirror p b h) (hb : Pivot p n b)
    (hp : Function.Injective p) (hc : Closed p n)
    (hr : Ready p B) (hB : B ≤ b.natAbs) (r : ℤ) (hrb : r % 2 ≠ b % 2) :
    ∃ u : ℤ, u % 4 = r % 4 ∧ p u < p b ∧ h.natAbs ≤ 2*u.natAbs ∧ 2*b.natAbs < u.natAbs := by
  by_cases hh : h.natAbs ≤ 4*b.natAbs
  · obtain ⟨u, hu, hut, hu2⟩ := hb.twice hp hc hr hB r hrb
    exact ⟨u, hu, hut, by omega⟩
  · by_cases he : h % 4 = r % 4
    · exact ⟨h, he, hm.prior, by omega⟩
    · have := hm.diff
      exact ⟨2*b-h, by omega, hm.other, by omega⟩

end Erdos195

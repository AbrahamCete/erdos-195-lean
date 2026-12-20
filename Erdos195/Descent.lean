import Erdos195.Mirror

/-! # Nested pivots

At the next depth, one of the grandchildren has no live demand. Use a
large old point of that grandchild. Its reflection lies outside the
preceding radius; its fourth term must therefore have been included.
This creates a later pivot, not just another point in the word.
-/

namespace Erdos195

variable {p : Ranking} {n B : ℕ} {b : ℤ}

private theorem child_coords {u i : ℤ} (hu : u % 2 = i) :
    2*(u/2)+i = u := by omega

private theorem next_arithmetic {u s i h b : ℤ}
    (hi : 0 ≤ i) (hi' : i ≤ 1) (hu : u % 2 = i) (hs : s % 2 = i)
    (hu' : h.natAbs ≤ 2*u.natAbs) (hb : 2*b.natAbs < u.natAbs)
    (hs' : (0 < u → s < 0) ∧ (u < 0 → 0 < s)) :
    h.natAbs < (2*u-s).natAbs ∧
    h.natAbs + 1 < 2*(3*(u/2)-2*(s/2)).natAbs ∧
    3*b.natAbs < (3*(u/2)-2*(s/2)).natAbs := by
  omega

set_option maxHeartbeats 600000 in
/-- After a pivot, a strictly larger pivot occurs in the other child at
the next depth. Its absolute record beats *every* point of that child
through the time of the parent pivot, in the coordinates of the child. -/
theorem Pivot.next (hb : Pivot p n b) (hp : Function.Injective p)
    (hg : Good p n) (hr : Ready p B) (hB : B ≤ b.natAbs) :
    ∃ i v : ℤ, (i = 0 ∨ i = 1) ∧ i ≠ b % 2 ∧
      Pivot (child p i) n v ∧ 3*b.natAbs < v.natAbs ∧
      (∀ x : ℤ, v.natAbs ≤ x.natAbs → p b < child p i x) := by
  obtain ⟨h, hm⟩ := hb.mirror hp hg.1 hr hB
  let i := 1 - b % 2
  have hi : 0 ≤ i := by unfold i; omega
  have hi' : i ≤ 1 := by unfold i; omega
  have hne : i ≠ b % 2 := by unfold i; omega
  have hpi := child_inj hp i
  have hgi := hg.descend i
  obtain ⟨j, hj, hq⟩ : ∃ j : ℤ, (j = 0 ∨ j = 1) ∧ Quiet (child p i) n j := by
    rcases AtNodes.root hgi.2 with hq | hq
    · exact ⟨0, Or.inl rfl, hq⟩
    · exact ⟨1, Or.inr rfl, hq⟩
  obtain ⟨u, hur, hut, hu2, hu3⟩ := hm.half hb hp hg.1 hr hB (2*j+i) (by omega)
  obtain ⟨s, hsr, hss, hsign⟩ := small_opposite u (u+2)
  have hu : u % 2 = i := by omega
  have hs : s % 2 = i := by omega
  have hh := hm.large
  have hst := hr.2 s u hss (by omega)
  have huq : child p i (u/2) = p u := by
    unfold child
    rw [child_coords hu]
  have hsq : child p i (s/2) = p s := by
    unfold child
    rw [child_coords hs]
  have har := next_arithmetic hi hi' hu hs hu2 hu3 hsign
  have hres := resolve_pair hpi hgi.1 (a := s/2) (b := u/2) (by
    rw [show (u/2)%2 = j by omega]
    exact hq) (by omega) (by rw [hsq, huq]; exact hst)
    (by rw [huq]; exact hut.trans hb.1.1)
  have hd : child p i (3*(u/2)-2*(s/2)) < n := by
    rcases hres with hc | hd
    · have hce : child p i (2*(u/2)-s/2) = p (2*u-s) := by
        unfold child
        congr 1
        omega
      rw [hce, huq] at hc
      exact False.elim (not_le_of_gt har.1 (hm.cap _ (by omega) (hc.trans hut)))
    · exact hd
  obtain ⟨v, hrec, hv, hva⟩ := record_exists hpi hd
  have hvj : v % 2 = j := by
    clear * - hv hur hsr hj hi hi'
    omega
  refine ⟨i, v, by omega, hne, ⟨hrec, by rw [hvj]; exact hq⟩, har.2.2.trans_le hva, ?_⟩
  intro x hx
  have he : (2*x+i) % 2 ≠ b % 2 := by omega
  have hx' : h.natAbs < (2*x+i).natAbs := by
    have hbnd := har.2.1
    clear * - hbnd hva hx hi hi'
    omega
  unfold child
  rcases lt_trichotomy (p b) (p (2*x+i)) with ht | ht | ht
  · exact ht
  · have := hp ht
    omega
  · exact False.elim (not_le_of_gt hx' (hm.cap _ he ht))

end Erdos195

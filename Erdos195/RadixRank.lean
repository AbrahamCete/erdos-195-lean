import Erdos195.Radix

/-! # Exact cuts and bijectivity of the interleaving -/

namespace Erdos195.Radix.Data.Valid
open Mantissa

variable {D : Data} (v : D.Valid)

theorem bounds {x : ℤ} {n : ℕ} (h : D.Shell n x) :
    D.limit n ≤ v.rank x ∧ v.rank x < D.limit (n+1) := by
  induction n generalizing x with
  | zero =>
    rw [v.base_eq h.2]
    exact ⟨not_lt.mp (mt (v.inner x h.2).mp (not_lt.mpr h.1)), v.bound x h.2⟩
  | succ n ih =>
    obtain ⟨ha, hb⟩ := ih ((v.shell_iff n x).mp h)
    have h₁ : D.gap n ≤ D.gap n * (D.digit n x + 1) :=
      le_mul_of_one_le_right (by omega) (by omega)
    have h₂ := Nat.mul_le_mul_left (D.gap n) (show D.digit n x + 1 ≤ D.L from v.digit_lt n x)
    rw [v.recurrence h]
    constructor
    · rw [← v.gap_eq n]
      exact Nat.add_le_add ha h₁
    · rw [← v.gap_mul n]
      exact Nat.add_lt_add_of_lt_of_le hb h₂

theorem cut (n : ℕ) (x : ℤ) : v.rank x < D.limit n ↔ mag x < D.radius n := by
  by_cases hx : mag x < D.radius 0
  · have hy := hx.trans (v.rad_mono (by decide : 0 < 1))
    have hu := (v.inner _ hy).mpr hx
    rw [v.base_eq hy]
    exact iff_of_true (hu.trans_le (v.lim_mono.monotone (Nat.zero_le _)))
      (hx.trans_le (v.rad_mono.monotone (Nat.zero_le _)))
  have hb : D.Shell (v.stage x) x := by
    obtain hs | hs := Nat.eq_zero_or_pos (v.stage x)
    · exact ⟨hs.symm ▸ not_lt.mp hx, v.upper x⟩
    · have h := v.lower x (show v.stage x = v.stage x-1+1 by omega)
      rwa [show v.stage x-1+1 = v.stage x by omega] at h
  obtain ⟨ha, hu⟩ := v.bounds hb
  rcases le_or_gt n (v.stage x) with h | h
  · exact iff_of_false (not_lt.mpr ((v.lim_mono.monotone h).trans ha))
      (not_lt.mpr ((v.rad_mono.monotone h).trans hb.1))
  · exact iff_of_true (hu.trans_le (v.lim_mono.monotone h))
      (hb.2.trans_le (v.rad_mono.monotone h))

theorem shell_rank {x : ℤ} {n : ℕ} :
    D.Shell n x ↔ D.limit n ≤ v.rank x ∧ v.rank x < D.limit (n+1) := by
  simp only [Shell, ← not_lt, v.cut]

theorem lanes {n : ℕ} {x y : ℤ} (hx : D.Shell (n+1) x) (hy : D.Shell (n+1) y)
    (hd : D.digit n x < D.digit n y) : v.rank x < v.rank y := by
  have ha := (v.bounds ((v.shell_iff _ _).mp hx)).2
  have hb := (v.bounds ((v.shell_iff _ _).mp hy)).1
  have ht := Nat.mul_le_mul_left (D.gap n) (show D.digit n x + 1 + 1 ≤ D.digit n y + 1 by omega)
  rw [Nat.mul_succ _ (D.digit n x+1)] at ht
  rw [v.recurrence hx, v.recurrence hy]
  have hs := v.gap_eq n
  omega

theorem lane_iff {n : ℕ} {x y : ℤ} (hx : D.Shell (n+1) x) (hy : D.Shell (n+1) y)
    (hd : x%D.L ≠ y%D.L) : v.rank x < v.rank y ↔ D.digit n x < D.digit n y := by
  have h := mt (v.digit_eq n x y).mp hd
  exact ⟨fun hxy => (lt_or_gt_of_ne h).resolve_right (fun hyx =>
    lt_asymm hxy (v.lanes hy hx hyx)), v.lanes hx hy⟩

theorem same_lane {n : ℕ} {x y : ℤ} (hx : D.Shell (n+1) x) (hy : D.Shell (n+1) y)
    (he : x%D.L = y%D.L) :
    v.rank x < v.rank y ↔ v.rank (x/D.L) < v.rank (y/D.L) := by
  rw [v.recurrence hx, v.recurrence hy, (v.digit_eq n x y).mpr he, Nat.add_lt_add_iff_right]

theorem down {x y : ℤ} (hx : D.radius 1 ≤ mag x) (hy : D.radius 1 ≤ mag y)
    (he : x%D.L = y%D.L) :
    v.rank x < v.rank y ↔ v.rank (x/D.L) < v.rank (y/D.L) := by
  obtain ⟨i, hi⟩ := v.outer hx
  obtain ⟨j, hj⟩ := v.outer hy
  rcases lt_trichotomy i j with h | rfl | h
  · exact iff_of_true ((v.bounds hi).2.trans_le
      ((v.lim_mono.monotone (Nat.succ_le_succ h)).trans (v.bounds hj).1))
      ((v.bounds ((v.shell_iff _ _).mp hi)).2.trans_le
        ((v.lim_mono.monotone h).trans (v.bounds ((v.shell_iff _ _).mp hj)).1))
  · exact v.same_lane hi hj he
  · exact iff_of_false (not_lt.mpr ((v.bounds hj).2.trans_le
      ((v.lim_mono.monotone (Nat.succ_le_succ h)).trans (v.bounds hi).1)).le)
      (not_lt.mpr ((v.bounds ((v.shell_iff _ _).mp hj)).2.trans_le
        ((v.lim_mono.monotone h).trans (v.bounds ((v.shell_iff _ _).mp hi)).1)).le)

theorem rank_inj : Function.Injective v.rank := by
  intro x y he
  obtain ⟨n, hn⟩ := v.contains x
  induction n generalizing x y with
  | zero =>
    have hy := (v.cut 1 y).mp (he ▸ (v.cut 1 x).mpr hn)
    rw [v.base_eq hn, v.base_eq hy] at he
    exact v.inj x y hn hy he
  | succ n ih =>
    by_cases h : mag x < D.radius (n+1)
    · exact ih he h
    have hx : D.Shell (n+1) x := ⟨not_lt.mp h, hn⟩
    have hy : D.Shell (n+1) y := v.shell_rank.mpr (he ▸ v.bounds hx)
    have hs : D.digit n x = D.digit n y := by
      rcases lt_trichotomy (D.digit n x) (D.digit n y) with hd | hd | hd
      · exact False.elim ((v.lanes hx hy hd).ne he)
      · exact hd
      · exact False.elim ((v.lanes hy hx hd).ne he.symm)
    have ht := (v.digit_eq _ _ _).mp hs
    rw [v.recurrence hx, v.recurrence hy, hs] at he
    have hh := ih (Nat.add_right_cancel he) ((v.shell_iff _ _).mp hx).2
    have ha := Int.ediv_mul_add_emod x (D.L:ℤ)
    rw [ht, hh, Int.ediv_mul_add_emod] at ha
    exact ha.symm

theorem onto : Function.Surjective v.rank := by
  intro i
  obtain ⟨n, h⟩ := v.contains (i:ℤ)
  have he : mag (i:ℤ) = i := by simp [mag]
  rw [he] at h
  let R := D.radius (n+1)
  let I := Finset.Ico (-(R:ℤ)) R
  let f : ℤ ↪ ℕ := ⟨v.rank, v.rank_inj⟩
  have h₁ : I.map f ⊆ Finset.range (2*R) := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_range.mpr ((v.cut (n+1) _).mpr (mag_lt.mpr (Finset.mem_Ico.mp hx)))
  have h₂ : I.map f = Finset.range (2*R) := by
    apply Finset.eq_of_subset_of_card_le h₁
    rw [Finset.card_map, Finset.card_range, Int.card_Ico]
    omega
  have hi : i ∈ I.map f := by
    rw [h₂, Finset.mem_range]
    unfold R; omega
  obtain ⟨x, _, he⟩ := Finset.mem_map.mp hi
  exact ⟨x, he⟩

noncomputable def enum : ℕ ≃ ℤ := (Equiv.ofBijective v.rank ⟨v.rank_inj, v.onto⟩).symm

end Erdos195.Radix.Data.Valid

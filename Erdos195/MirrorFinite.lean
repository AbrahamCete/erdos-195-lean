import Erdos195.MirrorTowers

/-!
# A finite order theorem, without any infinite four-free hypothesis

For a prefix just before b, its deficit at b counts earlier a for
which 2b−a has not already appeared in the sample. Such a point can
be outside the sample. The theorem is not a bound for triples lying
entirely in a finite set.
-/

open Finset

namespace Erdos195.Mirror

open Runs

variable {p : Ranking} {B W : Finset ℤ} {m k N O : ℕ}

theorem initial (hp : Function.Injective p) (sub : B ⊆ W)
    (hs : ∀ b ∈ B, #(earlier p W b) < m) : #B ≤ m := by
  rcases B.eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  obtain ⟨b,hb,hmax⟩ := exists_max_image B p h0
  have hh : B.erase b ⊆ earlier p W b := by
    intro a ha
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    exact mem_earlier.mpr ⟨sub ha,lt_of_le_of_ne (hmax _ ha) (hp.ne hne)⟩
  have := (card_le_card hh).trans_lt (hs b hb)
  rw [card_erase_of_mem hb] at this
  omega

variable {R T L U : ℕ}

theorem finite_window_at (sc : Scale p R T L U) (hp : Function.Injective p) (h4 : Event.Valid p W B)
    (sub : B ⊆ W) (ht : During p O N B) (hm : 0 < m)
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m)
    (hn : N ≤ m*R^k) :
    #B ≤ (352*L+U+8)*m*T^k := by
  let J := B.filter fun b => #(earlier p W b) < 8*m
  have hj : #J ≤ 8*m :=
    initial hp ((filter_subset _ B).trans sub) (fun _ hb => (mem_filter.mp hb).2)
  have hh : #(B \ J) ≤ (352*L+U)*m*T^k := by
    refine abundant_at sc hp (h4.sub Subset.rfl sdiff_subset) (ht.sub sdiff_subset)
      hm ?_ (fun _ hb => hl _ (mem_sdiff.mp hb).1) hn
    intro b hb
    obtain ⟨h,h'⟩ := mem_sdiff.mp hb
    exact le_of_not_gt fun he => h' (mem_filter.mpr ⟨h,he⟩)
  have hu := Nat.mul_le_mul_left m (pow_pos sc.growth k)
  rw [← card_sdiff_add_card_eq_card (show J ⊆ B from filter_subset _ _)]
  nlinarith only [hu,hj,hh,hm]

theorem finite_at (sc : Scale p R T L U) (hp : Function.Injective p) (h4 : Climb.Clean p W)
    (sub : B ⊆ W) (hm : 0 < m)
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m)
    (hn : #W ≤ m*R^k) :
    #B ≤ (U+8)*m*T^k := by
  let J := B.filter fun b => #(earlier p W b) < 8*m
  have hj : #J ≤ 8*m :=
    initial hp ((filter_subset _ B).trans sub) (fun _ hb => (mem_filter.mp hb).2)
  have hh : #(B \ J) ≤ U*m*T^k := by
    refine tower_at sc (Event.Valid.of_local h4) hm ?_
      (fun _ hb => hl _ (mem_sdiff.mp hb).1) (fun _ _ => (card_filter_le _ _).trans hn)
    intro b hb
    obtain ⟨h,h'⟩ := mem_sdiff.mp hb
    exact le_of_not_gt fun he => h' (mem_filter.mpr ⟨h,he⟩)
  have hu := Nat.mul_le_mul_left m (pow_pos sc.growth k)
  rw [← card_sdiff_add_card_eq_card (show J ⊆ B from filter_subset _ _)]
  nlinarith only [hu,hj,hh]

/-- A finite time-window version. Earlier parts of W are unrestricted:
only a four reaching an event by its second point could matter. -/
theorem finite_window (hp : Function.Injective p) (h4 : Event.Valid p W B)
    (sub : B ⊆ W) (ht : During p O N B) (hm : 0 < m)
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m)
    (hn : N ≤ m*9^k) :
    #B ≤ 4000*m*6^k := by
  apply (finite_window_at (ternary_scale hp) hp h4 sub ht hm hl hn).trans
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- Every finite sample W of size ≤m·9^k, ranked without a monotone
four *inside W*, has at most 2120m·6^k points b whose earlier sample
fails reflection about b at at most m places. Rank gaps are immaterial. -/
theorem finite (hp : Function.Injective p) (h4 : Climb.Clean p W)
    (sub : B ⊆ W) (hm : 0 < m)
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m)
    (hn : #W ≤ m*9^k) :
    #B ≤ 2120*m*6^k :=
  finite_at (ternary_scale hp) hp h4 sub hm hl hn

end Erdos195.Mirror

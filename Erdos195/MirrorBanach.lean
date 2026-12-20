import Erdos195.MirrorWindow

/-! # The exceptional visit indices form a set of upper Banach density zero -/

open Finset

namespace Erdos195.Mirror

open Runs

variable {p : Ranking} {B : Finset ℤ} {O N m : ℕ}

/-- Every fixed modulus, all its signed residue pairs simultaneously,
arbitrarily many distinct triples, all after an arbitrary fixed time.
The exceptional visits have upper Banach density zero. -/
theorem frequent_window (hp : Function.Injective p) (h4 : FourFree p)
    (L K d D : ℕ) (hd : 0 < d) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ O : ℕ, D*#(sparse hp (O+N) L K d \ old hp O) ≤ N := by
  classical
  let m := 10*D*d*d+L+K+6
  obtain ⟨T,ht⟩ := reserve hp hd m
  refine ⟨3^(256*m)+2*D*T,?_⟩
  intro N hN O
  let B := sparse hp (O+N) L K d \ old hp O
  let F := B \ old hp T
  have hc (b : ℤ) (hb : b ∈ F) : ∃ i ∈ range d, b ∈ missed hp (O+N) d m i \ old hp O := by
    obtain ⟨hb1,hb2⟩ := mem_sdiff.mp hb
    obtain ⟨hb1,ho⟩ := mem_sdiff.mp hb1
    obtain ⟨hn,h,hc⟩ := mem_sparse.mp hb1
    let i := (h%d).toNat
    have hl := Int.emod_nonneg h (show (d:ℤ) ≠ 0 by omega)
    have hi : i < d := by
      have := Int.emod_lt_of_pos h (show (0:ℤ) < d by omega)
      unfold i
      omega
    rw [clip_mod,← Int.toNat_of_nonneg hl] at hc
    have he := ht b (le_of_not_gt (fun h => hb2 (mem_old.mpr h))) i hi
    have hl' : #(arms hp d i b) ≤ m := by
      have := clip_cost hp L d i b
      change #(clipped hp L d i b) < K at hc
      unfold m
      omega
    exact ⟨i,mem_range.mpr hi,mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_old.mpr hn,hl',hl'.trans_lt he⟩,ho⟩⟩
  have hh := Runs.union_price (fun i : ℕ => missed hp (O+N) d m i \ old hp O) hc
    (fun i _ => quota_window hp h4 hd i O (show 6 ≤ m by unfold m;omega) (by omega))
  rw [card_range] at hh
  have hpay : 2*D*#F ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 5*d*d by positivity)
    have := Nat.mul_le_mul_right (#F) (show 10*D*d*d ≤ m by unfold m;omega)
    nlinarith
  have hb : #B ≤ #F+T := by
    have h := card_union_le F (old hp T)
    have hs : B ⊆ F ∪ old hp T := by
      intro b hb
      by_cases hx : b ∈ old hp T
      · exact mem_union_right _ hx
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hb,hx⟩)
    exact (card_le_card hs).trans (h.trans (Nat.add_le_add_left (old_le hp T) _))
  have hg := Nat.mul_le_mul_left D hb
  change D*#B ≤ N
  have hT : 2*D*T ≤ N := le_trans (Nat.le_add_left _ _) hN
  nlinarith only [hpay,hg,hT]


/-- No residue restriction: a logarithmically growing target and an
explicit density bound, independent even of the ranking. -/
theorem logarithmic (hp : Function.Injective p) (h4 : FourFree p)
    (ht : During p O N B)
    (hl : ∀ b ∈ B, #(arms hp 1 0 b) ≤ m)
    (hm : 6 ≤ m) (hn : 3^(256*m) ≤ N) :
    m*#B ≤ 5*N := by
  let W := sample hp (O+N) 1 0 0
  let J := B.filter (fun b => #(earlier p W b) ≤ m)
  have he (b : ℤ) (hb : b ∈ B) :
      earlier p W b = candidates hp 1 0 b :=
    sample_eq hp (ht b hb).2 (one_dvd _)
  have hj : #J ≤ m+1 := by
    rcases J.eq_empty_or_nonempty with h0 | h0
    · simp [h0]
    obtain ⟨b,hb,hmax⟩ := exists_max_image J p h0
    have h' := (mem_filter.mp hb).2
    have sub : J.erase b ⊆ earlier p W b := by
      intro a ha
      obtain ⟨hne,ha⟩ := mem_erase.mp ha
      rw [he b (mem_filter.mp hb).1]
      exact mem_candidates.mpr ⟨lt_of_le_of_ne (hmax _ ha) (hp.ne hne),Or.inl (one_dvd _)⟩
    have := (card_le_card sub).trans h'
    rw [card_erase_of_mem hb] at this
    omega
  have hh : m*#(B \ J) ≤ 4*N := by
    refine few_window (W := W) hp h4 (ht.sub sdiff_subset) ?_ ?_ hm hn
    · intro b hb
      obtain ⟨h,h'⟩ := mem_sdiff.mp hb
      exact lt_of_not_ge fun he => h' (mem_filter.mpr ⟨h,he⟩)
    · intro b hb
      have hb' := (mem_sdiff.mp hb).1
      rw [he b hb',loss_eq]
      exact hl b hb'
  have h' : m*#J ≤ N := by
    have : m*(m+1) ≤ (m+1)^3 := by nlinarith [Nat.zero_le (m^3)]
    exact (Nat.mul_le_mul_left m hj).trans (this.trans (poly_window hn))
  rw [← card_sdiff_add_card_eq_card (show J ⊆ B from filter_subset _ _),mul_add]
  omega

end Erdos195.Mirror

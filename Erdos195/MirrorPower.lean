import Erdos195.EventSigned
import Erdos195.MirrorWindow

/-!
# Power savings for perfect reflection centres

Two consecutive centres t,c transport every member of the earlier
sample by 2(c−t). The lag fits exactly into the event calculus.
-/

open Finset

namespace Erdos195.Mirror

open Runs

variable {p : Ranking} {B W : Finset ℤ} {b c l : ℤ} {O N j : ℕ}

theorem nested (W : Finset ℤ) (h : p b ≤ p c) :
    earlier p W b ⊆ earlier p W c :=
  fun _ hx => mem_earlier.mpr ⟨(mem_earlier.mp hx).1,(mem_earlier.mp hx).2.trans_le h⟩

private theorem next_point (hp : Function.Injective p) (hl : l ∈ B)
    (htop : ∀ t ∈ B, p t ≤ p l) (t : ℤ) (ht : t ∈ B.erase l) :
    ∃ c ∈ B, p t < p c ∧ ∀ u ∈ B, p t < p u → p c ≤ p u := by
  let J := B.filter fun u => p t < p u
  obtain ⟨hne,ht⟩ := mem_erase.mp ht
  have he : J.Nonempty := ⟨l,mem_filter.mpr ⟨hl,lt_of_le_of_ne (htop t ht) (hp.ne hne)⟩⟩
  obtain ⟨c,hc,hm⟩ := exists_min_image J p he
  exact ⟨c,(mem_filter.mp hc).1,(mem_filter.mp hc).2,
    fun u hu hh => hm u (mem_filter.mpr ⟨hu,hh⟩)⟩

theorem successive (hp : Function.Injective p) (hl : l ∈ B)
    (htop : ∀ t ∈ B, p t ≤ p l)
    (hm : ∀ b ∈ B, loss (earlier p W b) b = ∅) :
    ∃ d : ℤ → ℤ, (∀ t ∈ B.erase l, d t ≠ 0) ∧
      Event.Moves p (earlier p W l) (B.erase l) 1 d := by
  choose! c hc using next_point hp hl htop
  let d (t : ℤ) := 2*c t-2*t
  have sym (t : ℤ) (ht : t ∈ B) (x : ℤ) (hx : x ∈ earlier p W t) :
      2*t-x ∈ earlier p W t := by
    by_contra hn
    have hh := mem_loss.mpr ⟨hx,hn⟩
    rw [hm t ht] at hh
    exact notMem_empty _ hh
  refine ⟨d,?_,?_⟩
  · intro t ht
    have : t ≠ c t := fun he => (hc t ht).2.1.ne (congrArg p he)
    unfold d
    omega
  · intro t ht x hx hh
    obtain ⟨hc1,hc2,hc3⟩ := hc t ht
    have hx' : x ∈ earlier p W t := mem_earlier.mpr ⟨(mem_earlier.mp hx).1,hh⟩
    have h1 := sym t (mem_of_mem_erase ht) x hx'
    have h2 := sym (c t) hc1 _ (nested W hc2.le h1)
    rw [show 2*c t-(2*t-x) = x+1*d t by unfold d;ring] at h2
    exact ⟨nested W (htop _ hc1) h2, fun u hu hu' =>
      (mem_earlier.mp h2).2.trans_le (hc3 u (mem_of_mem_erase hu) hu')⟩

/-- The window charge may be measured in new points of W alone, even
when none of the centres are in W. -/
theorem power_gap {E : Finset ℤ} (hp : Function.Injective p) (h4 : Event.Valid p W B)
    (hE : E.Nonempty) (he : ∀ b ∈ B, E ⊆ earlier p W b)
    (hm : ∀ b ∈ B, loss (earlier p W b) b = ∅)
    (hc : #(W \ E) ≤ N) (hn : N ≤ 3^j) :
    (#B-1)^2 ≤ 16*2^j*N := by
  rcases B.eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  obtain ⟨l,hl,hmax⟩ := exists_max_image B p h0
  obtain ⟨d,hd,h⟩ := successive hp hl hmax hm
  have hi (x : ℤ) (hx : x ∈ E) (t : ℤ) (ht : t ∈ B.erase l) :
      p x < p t := (mem_earlier.mp (he t (mem_of_mem_erase ht) hx)).2
  have gap : #(earlier p W l \ E) ≤ N := by
    refine le_trans (card_le_card ?_) hc
    intro x hx
    obtain ⟨hx1,hx2⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_earlier.mp hx1).1,hx2⟩
  have hh := h.signed hp (h4.sub (filter_subset _ _) (erase_subset _ _)) hd hE (he _ hl) hi gap hn
  rwa [card_erase_of_mem hl] at hh

theorem perfect {E : Finset ℤ} {k : ℕ} (hp : Function.Injective p) (h4 : Event.Valid p W B)
    (hE : E.Nonempty) (he : ∀ b ∈ B, E ⊆ earlier p W b)
    (hm : ∀ b ∈ B, loss (earlier p W b) b = ∅)
    (hc : #(W \ E) ≤ 9^k) :
    #B ≤ 5*6^k := by
  have hh := power_gap (j := 2*k) hp h4 hE he hm hc
    (by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) k)
  have heq : 16*2^(2*k)*9^k = (4*6^k)^2 := by
    rw [pow_mul 2,mul_pow,← pow_mul 6,mul_comm k 2,pow_mul 6]
    rw [mul_assoc,← mul_pow]
    norm_num
  rw [heq] at hh
  have hs : #B-1 ≤ 4*6^k := le_of_not_gt fun h =>
    hh.not_gt (Nat.pow_lt_pow_left h (by decide))
  have : 0 < 6^k := by positivity
  omega

/-- All but the first centre cost power growth in the number of sample
arrivals. The sample, its historic part and the first centre are free. -/
theorem power (hp : Function.Injective p) (h4 : FourFree p)
    (ht : During p O N B)
    (he : ∀ b ∈ B, (earlier p W b).Nonempty)
    (hm : ∀ b ∈ B, loss (earlier p W b) b = ∅)
    (hn : N ≤ 3^j) :
    (#B-1)^2 ≤ 16*2^j*N := by
  rcases B.eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  obtain ⟨b,hb,hmin⟩ := exists_min_image B p h0
  obtain ⟨l,hl,hmax⟩ := exists_max_image B p h0
  obtain ⟨d,hd,h⟩ := successive hp hl hmax hm
  have hi (x : ℤ) (hx : x ∈ earlier p W b) (t : ℤ) (ht : t ∈ B.erase l) :
      p x < p t := (mem_earlier.mp hx).2.trans_le (hmin _ (mem_of_mem_erase ht))
  have gap : #(earlier p W l \ earlier p W b) ≤ N := by
    apply During.size hp (A := O)
    intro x hx
    obtain ⟨hx1,hx2⟩ := mem_sdiff.mp hx
    obtain ⟨hx1,hx3⟩ := mem_earlier.mp hx1
    have hh : p b ≤ p x := le_of_not_gt fun h => hx2 (mem_earlier.mpr ⟨hx1,h⟩)
    exact ⟨(ht _ hb).1.trans hh,hx3.trans (ht _ hl).2⟩
  have hh := h.signed hp (Event.Valid.of_free h4) hd (he b hb) (nested W (hmin _ hl)) hi gap hn
  rwa [card_erase_of_mem hl] at hh

/-- Every prior eligible point would be required to have an earlier
mirror. Fixing the residue class of the centre makes eligibility stable. -/
theorem power_residue {d r h : ℤ} (hp : Function.Injective p) (h4 : FourFree p)
    (ht : During p O N B) (hd : ∀ b ∈ B, d ∣ b-r)
    (he : ∀ b ∈ B, (candidates hp d h b).Nonempty)
    (hm : ∀ b ∈ B, arms hp d h b = ∅) (hn : N ≤ 3^j) :
    (#B-1)^2 ≤ 16*2^j*N := by
  refine power (W := sample hp (O+N) d h r) hp h4 ht ?_ ?_ hn
  · intro b hb
    rw [sample_eq hp (ht b hb).2 (hd b hb)]
    exact he _ hb
  · intro b hb
    rw [sample_eq hp (ht b hb).2 (hd b hb),loss_eq]
    exact hm _ hb

end Erdos195.Mirror

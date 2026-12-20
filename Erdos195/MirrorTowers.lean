import Erdos195.MirrorEpoch

/-!
# Summing the reflection estimates across scales

Group centres by the size of the sample seen so far, not by their own
ranks. Epoch costs form a geometric series. All centres that already
have a sample as large as the entire time window fit in one more epoch,
regardless of how far out in time that window lies.
-/

open Finset

namespace Erdos195.Mirror

open Runs

variable {p : Ranking} {B W : Finset ℤ} {m k N O : ℕ}

/-- Transfer a geometric bound for perfect centres to bounded deficits.
R is the growth factor of the sample size, T of the perfect-centre bound,
L its leading constant and U the sum-of-epochs constant. -/
structure Scale (p : Ranking) (R T L U : ℕ) : Prop where
  pos : 0 < R
  cap : R ≤ 9
  growth : 0 < T
  cost : ∀ i, PerfectBound p (R^i) (L*T^i)
  balance : 352*L*T + U ≤ U*T

theorem ternary_scale (hp : Function.Injective p) : Scale p 9 6 5 2112 :=
  ⟨by decide,by decide,by decide,old_bound hp,by decide⟩

variable {R T L U : ℕ}

private theorem segment (sc : Scale p R T L U) (h4 : Event.Valid p W B)
    (hm : 0 < m) (hs : ∀ b ∈ B, 8*m ≤ #(earlier p W b))
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m)
    (hh : ∀ b ∈ B, ∀ c ∈ B,
      #(earlier p W c) ≤ 9*#(earlier p W b) ∧
        #(earlier p W c \ earlier p W b) ≤ m*R^k) :
    #B ≤ 352*L*m*T^k := by
  rcases B.eq_empty_or_nonempty with h0 | he
  · simp [h0]
  obtain ⟨u,hu,hmin⟩ := exists_min_image B p he
  obtain ⟨v,hv,hmax⟩ := exists_max_image B p he
  have eq (b : ℤ) (hb : b ∈ B) :
      earlier p (earlier p W v) b = earlier p W b := by
    ext x
    simp only [mem_earlier]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_le (hmax _ hb)⟩,h.2⟩⟩
  obtain ⟨hw,hg⟩ := hh u hu v hv
  have hfn : 352*L*m*T^k = 352*m*(L*T^k) := by ring
  rw [hfn]
  apply epoch_at (pow_pos sc.pos k) (sc.cost k) (h4.sub (show earlier p W v ⊆ W from filter_subset _ _) Subset.rfl) hm (hs u hu) hw _ _ hg
  · intro b hb
    rw [eq b hb]
    exact nested W (hmin b hb)
  · intro b hb
    rw [eq b hb]
    exact hl _ hb

theorem tower_at (sc : Scale p R T L U) (h4 : Event.Valid p W B)
    (hm : 0 < m) (hs : ∀ b ∈ B, 8*m ≤ #(earlier p W b))
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m)
    (hu : ∀ b ∈ B, #(earlier p W b) ≤ m*R^k) :
    #B ≤ U*m*T^k := by
  induction k generalizing B with
  | zero =>
    have hh : B = ∅ := by
      apply eq_empty_of_forall_notMem
      intro b hb
      have := hs b hb
      have h := hu b hb
      rw [pow_zero,mul_one] at h
      omega
    simp [hh]
  | succ k ih =>
    let J := B.filter fun b => #(earlier p W b) ≤ m*R^k
    have sub : J ⊆ B := filter_subset _ _
    have tj := ih (B := J) (h4.sub Subset.rfl sub) (fun b hb => hs b (sub hb))
      (fun b hb => hl b (sub hb)) (fun _ hb => (mem_filter.mp hb).2)
    have th : #(B \ J) ≤ 352*L*m*T^(k+1) := by
      apply segment sc (h4.sub Subset.rfl sdiff_subset) hm (fun b hb => hs b (mem_sdiff.mp hb).1)
        (fun b hb => hl b (mem_sdiff.mp hb).1)
      intro b hb c hc
      obtain ⟨hb1,hb2⟩ := mem_sdiff.mp hb
      have h0 : m*R^k < #(earlier p W b) := lt_of_not_ge
        (fun h => hb2 (mem_filter.mpr ⟨hb1,h⟩))
      have hc' := hu c (mem_sdiff.mp hc).1
      refine ⟨?_,(card_le_card sdiff_subset).trans hc'⟩
      rw [pow_succ,← mul_assoc] at hc'
      have := Nat.mul_le_mul_left (m*R^k) sc.cap
      omega
    rw [← card_sdiff_add_card_eq_card sub]
    refine le_trans (Nat.add_le_add th tj) ?_
    rw [pow_succ T]
    convert Nat.mul_le_mul_right (m*T^k) sc.balance using 1 <;> ring

theorem tower (hp : Function.Injective p) (h4 : Event.Valid p W B)
    (hm : 0 < m) (hs : ∀ b ∈ B, 8*m ≤ #(earlier p W b))
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m)
    (hu : ∀ b ∈ B, #(earlier p W b) ≤ m*9^k) :
    #B ≤ 2112*m*6^k :=
  tower_at (ternary_scale hp) h4 hm hs hl hu

theorem sample_gap (hp : Function.Injective p) (ht : During p O N B)
    {b c : ℤ} (hb : b ∈ B) (hc : c ∈ B) (W : Finset ℤ) :
    #(earlier p W c \ earlier p W b) ≤ N := by
  apply During.size hp (A := O)
  intro x hx
  obtain ⟨hx1,hx2⟩ := mem_sdiff.mp hx
  obtain ⟨hx1,hx3⟩ := mem_earlier.mp hx1
  have hh : p b ≤ p x := le_of_not_gt fun h => hx2 (mem_earlier.mpr ⟨hx1,h⟩)
  exact ⟨(ht _ hb).1.trans hh,hx3.trans (ht _ hc).2⟩

theorem abundant_at (sc : Scale p R T L U) (hp : Function.Injective p) (h4 : Event.Valid p W B)
    (ht : During p O N B) (hm : 0 < m)
    (hs : ∀ b ∈ B, 8*m ≤ #(earlier p W b))
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m)
    (hn : N ≤ m*R^k) :
    #B ≤ (352*L+U)*m*T^k := by
  let J := B.filter fun b => #(earlier p W b) ≤ m*R^k
  have sub : J ⊆ B := filter_subset _ _
  have tj := tower_at (B := J) sc (h4.sub Subset.rfl sub) hm (fun b hb => hs b (sub hb))
    (fun b hb => hl b (sub hb)) (fun _ hb => (mem_filter.mp hb).2)
  have th : #(B \ J) ≤ 352*L*m*T^k := by
    apply segment sc (h4.sub Subset.rfl sdiff_subset) hm (fun b hb => hs b (mem_sdiff.mp hb).1)
      (fun b hb => hl b (mem_sdiff.mp hb).1)
    intro b hb c hc
    obtain ⟨hb1,hb2⟩ := mem_sdiff.mp hb
    have h0 : m*R^k < #(earlier p W b) := lt_of_not_ge
      (fun h => hb2 (mem_filter.mpr ⟨hb1,h⟩))
    have hg := (sample_gap hp ht hb1 (mem_sdiff.mp hc).1 W).trans hn
    refine ⟨?_,hg⟩
    have hh : earlier p W c ⊆ (earlier p W c \ earlier p W b) ∪ earlier p W b := by
      intro x hx
      by_cases h : x ∈ earlier p W b
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
    have := (card_le_card hh).trans (card_union_le _ _)
    omega
  rw [← card_sdiff_add_card_eq_card sub]
  refine le_trans (Nat.add_le_add th tj) ?_
  exact le_of_eq (by ring)

/-- Uniform in the reference sample W, the origin, and the ranking. -/
theorem abundant (hp : Function.Injective p) (h4 : Event.Valid p W B)
    (ht : During p O N B) (hm : 0 < m)
    (hs : ∀ b ∈ B, 8*m ≤ #(earlier p W b))
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m)
    (hn : N ≤ m*9^k) :
    #B ≤ 3872*m*6^k :=
  abundant_at (ternary_scale hp) hp h4 ht hm hs hl hn

end Erdos195.Mirror

import Erdos195.MirrorDebt

/-! # Counting low-deficit centres by charging distinct run prefixes -/

open Finset

namespace Erdos195.Mirror

open Runs

variable {p : Ranking} {B W : Finset ℤ} {N m : ℕ}

theorem isolated {A : Finset ℤ} (hm : 0 < m)
    (ht : ∀ b ∈ A, p b < N)
    (hs : ∀ b ∈ A, ∀ c ∈ A, b ≠ c → p b+m < p c ∨ p c+m < p b) :
    #A ≤ N/m+1 := by
  rw [← card_range (N/m+1)]
  apply card_le_card_of_injOn (fun b => p b/m)
  · intro b hb
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (ht b hb).le))
  · intro b hb c hc he
    by_contra hn
    have hg := hs b hb c hc hn
    have h1 := Nat.mod_add_div (p b) m
    have h2 := Nat.mod_add_div (p c) m
    change p b/m = p c/m at he
    rw [he] at h1
    have h3 := Nat.mod_lt (p b) hm
    have h4 := Nat.mod_lt (p c) hm
    omega

theorem next_charge (hp : Function.Injective p)
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m)
    (he : ∀ b ∈ B, m < #(earlier p W b))
    (b : ℤ) (hb : b ∈ B) (c : ℤ) (hc : c ∈ B)
    (hs : p b < p c) (hg : p c ≤ p b+m) :
    ∃ w ∈ W, Simple p W (3*m) w ∧ earlier p W b = past p W w := by
  have hn : (earlier p W b).Nonempty := card_pos.mp (by have := he b hb; omega)
  obtain ⟨w,hw,hmax⟩ := exists_max_image (earlier p W b) p hn
  obtain ⟨hw1,hw2⟩ := mem_earlier.mp hw
  have eq : earlier p W b = past p W w := by
    ext x
    constructor
    · exact fun h => mem_past.mpr ⟨(mem_earlier.mp h).1,hmax x h⟩
    · intro hx
      obtain ⟨h1,h2⟩ := mem_past.mp hx
      exact mem_earlier.mpr ⟨h1,h2.trans_lt hw2⟩
  have ht := short hp hs hg (hl b hb) (hl c hc)
  rw [eq] at ht
  have hne : b ≠ c := fun h => hs.ne (congrArg p h)
  exact ⟨w,hw1,simple_of_rim (by omega) ht,eq⟩

/-- Finite form. The marked centres need not belong to W. A centre with
at most m failures must have more than m earlier candidates; otherwise
its test would be vacuous. -/
theorem budget (hp : Function.Injective p) (h4 : FourFree p)
    (ht : ∀ b ∈ B, p b < N) (cap : #W ≤ N)
    (he : ∀ b ∈ B, m < #(earlier p W b))
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m)
    (hm : 0 < m) (hn : 3^(150*m) ≤ N) :
    16^m*#B ≤ 16^m*(N/m+1)+207*m^2*N*(m+1)^2 := by
  classical
  let next (b : ℤ) := ∃ c ∈ B, p b < p c ∧ p c ≤ p b+m
  let A := B.filter (fun b => ¬ next b)
  let M := W.filter (Simple p W (3*m))
  let C (w : ℤ) := B.filter (fun b => earlier p W b = past p W w)
  have ha : #A ≤ N/m+1 := by
    apply isolated (p := p) hm (fun b hb => ht b (mem_filter.mp hb).1)
    intro b hb c hc hne
    obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
    obtain ⟨hc1,hc2⟩ := mem_filter.mp hc
    rcases (hp.ne hne).lt_or_gt with h | h
    · exact Or.inl (lt_of_not_ge (fun hg => hb2 ⟨c,hc1,h,hg⟩))
    · exact Or.inr (lt_of_not_ge (fun hg => hc2 ⟨b,hb1,h,hg⟩))
  have cov (b : ℤ) (hb : b ∈ B \ A) : ∃ w ∈ M, b ∈ C w := by
    obtain ⟨hb1,hb2⟩ := mem_sdiff.mp hb
    have hnext : next b := of_not_not fun h => hb2 (mem_filter.mpr ⟨hb1,h⟩)
    obtain ⟨c,hc,hs,hg⟩ := hnext
    obtain ⟨w,hw,hc,eq⟩ := next_charge hp hl he b hb1 c hc hs hg
    exact ⟨w,mem_filter.mpr ⟨hw,hc⟩,mem_filter.mpr ⟨hb1,eq⟩⟩
  have bound (w : ℤ) (_ : w ∈ M) : 1*#(C w) ≤ (m+1)^2 := by
    rw [one_mul]
    rcases (C w).eq_empty_or_nonempty with h0 | ⟨b,hb⟩
    · simp [h0]
    obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
    have h' := he b hb1
    rw [hb2] at h'
    apply multiplicity h'
    intro z hz
    obtain ⟨hz1,hz2⟩ := mem_filter.mp hz
    rw [← hz2]
    exact hl z hz1
  have hC := union_price C cov bound
  rw [one_mul,card_sdiff_of_subset (show A ⊆ B from filter_subset _ _)] at hC
  have hM : 16^m*#M ≤ 207*m^2*N :=
    rare hp h4 (show M ⊆ W from filter_subset _ _) (fun _ hw => (mem_filter.mp hw).2) cap hn
  have h' := Nat.mul_le_mul_left (16^m)
    (show #B ≤ N/m+1+#M*(m+1)^2 by omega)
  rw [Nat.mul_add,← Nat.mul_assoc (16^m) (#M)] at h'
  exact h'.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hM) _)

private theorem shrink (hm : 6 ≤ m) : 207*(m+1)^5 ≤ 16^m := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    have h := Nat.pow_le_pow_left (show 2*(m+1+1) ≤ 3*(m+1) by omega) 5
    rw [mul_pow,mul_pow] at h
    norm_num at h
    rw [pow_succ 16]
    omega

theorem few (hp : Function.Injective p) (h4 : FourFree p)
    (ht : ∀ b ∈ B, p b < N) (cap : #W ≤ N)
    (he : ∀ b ∈ B, m < #(earlier p W b))
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m)
    (hm : 6 ≤ m) (hn : 3^(150*m) ≤ N) :
    m*#B ≤ 3*N := by
  have hh := budget hp h4 ht cap he hl (by omega) hn
  have h1 : m*(N/m+1) ≤ 2*N := by
    have h := Nat.mul_div_le N m
    have hm' := (Nat.lt_pow_self (n := 150*m) (a := 3) (by decide)).trans_le hn
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have h2 : m*(207*m^2*N*(m+1)^2) ≤ 16^m*N := by
    have h' : 207*m^3*(m+1)^2 ≤ 16^m := by
      have := Nat.mul_le_mul_right ((m+1)^2)
        (Nat.mul_le_mul_left 207 (Nat.pow_le_pow_left (show m ≤ m+1 by omega) 3))
      exact this.trans (by convert shrink hm using 1;ring)
    convert Nat.mul_le_mul_right N h' using 1
    ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 16^m by positivity)
  have := Nat.mul_le_mul_left m hh
  have := Nat.mul_le_mul_left (16^m) h1
  nlinarith

end Erdos195.Mirror

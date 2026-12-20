import Erdos195.MirrorAll
import Erdos195.RunLocalRare

/-!
# Reflection deficits in any window of visits

The reference set may have arbitrarily many points before the window.
All charges to such an old prefix have the same target: the entire
reference set earlier than the window.
-/

open Finset

namespace Erdos195.Mirror

open Runs

variable {p : Ranking} {B W : Finset ℤ} {A N m : ℕ}

private theorem budget_window (hp : Function.Injective p) (h4 : FourFree p)
    (ht : During p A N B)
    (he : ∀ b ∈ B, m < #(earlier p W b))
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m)
    (hm : 6 ≤ m) (hn : 3^(256*m) ≤ N) :
    ∃ n : ℕ, 16^m*n ≤ 500*m^2*N ∧ #B ≤ N/m+1+(n+1)*(m+1)^2 := by
  classical
  let next (b : ℤ) := ∃ c ∈ B, p b < p c ∧ p c ≤ p b+m
  let J := B.filter (fun b => ¬ next b)
  let M := W.filter (fun w => Simple p W (3*m) w ∧ A ≤ p w ∧ p w < A+N)
  let U := W.filter (fun w => p w < A)
  let I := insert U (M.image (past p W))
  let C (E : Finset ℤ) := B.filter (fun b => earlier p W b = E)
  have hj : #J ≤ N/m+1 := by
    apply isolated (p := fun b => p b-A) (by omega : 0 < m)
    · intro b hb
      have := ht b (mem_filter.mp hb).1
      omega
    intro b hb c hc hne
    obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
    obtain ⟨hc1,hc2⟩ := mem_filter.mp hc
    have := (ht b hb1).1
    have := (ht c hc1).1
    rcases (hp.ne hne).lt_or_gt with h | h
    · have h' := lt_of_not_ge (fun hg => hb2 ⟨c,hc1,h,hg⟩)
      omega
    · have h' := lt_of_not_ge (fun hg => hc2 ⟨b,hb1,h,hg⟩)
      omega
  have cov (b : ℤ) (hb : b ∈ B \ J) : ∃ E ∈ I, b ∈ C E := by
    obtain ⟨hb1,hb2⟩ := mem_sdiff.mp hb
    have hnext : next b := of_not_not fun h => hb2 (mem_filter.mpr ⟨hb1,h⟩)
    obtain ⟨c,hc,hs,hg⟩ := hnext
    obtain ⟨w,hw,hc,eq⟩ := next_charge hp hl he b hb1 c hc hs hg
    have hw' : p w < p b := (mem_earlier.mp
      (eq.symm ▸ (mem_past.mpr ⟨hw,le_rfl⟩ : w ∈ past p W w) :
        w ∈ earlier p W b)).2
    have ht' := ht b hb1
    refine ⟨earlier p W b,?_,mem_filter.mpr ⟨hb1,rfl⟩⟩
    by_cases ha : A ≤ p w
    · exact mem_insert_of_mem (mem_image.mpr
        ⟨w,mem_filter.mpr ⟨hw,hc,ha,by omega⟩,eq.symm⟩)
    · apply mem_insert.mpr
      left
      ext z
      constructor
      · intro hz
        rw [eq] at hz
        obtain ⟨h1,h2⟩ := mem_past.mp hz
        exact mem_filter.mpr ⟨h1,by omega⟩
      · intro hz
        obtain ⟨h1,h2⟩ := mem_filter.mp hz
        exact mem_earlier.mpr ⟨h1,by omega⟩
  have bound (E : Finset ℤ) (_ : E ∈ I) : 1*#(C E) ≤ (m+1)^2 := by
    rw [one_mul]
    rcases (C E).eq_empty_or_nonempty with h0 | ⟨b,hb⟩
    · simp [h0]
    obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
    have h' := he b hb1
    rw [hb2] at h'
    apply multiplicity h'
    intro z hz
    obtain ⟨hz1,hz2⟩ := mem_filter.mp hz
    rw [← hz2]
    exact hl z hz1
  have hI : #I ≤ #M+1 := (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
  have hC := (union_price C cov bound).trans (Nat.mul_le_mul_right _ hI)
  rw [one_mul,card_sdiff_of_subset (show J ⊆ B from filter_subset _ _)] at hC
  refine ⟨#M,?_,by omega⟩
  exact rare_window hp h4 (show M ⊆ W from filter_subset _ _) (fun _ hw => (mem_filter.mp hw).2.1)
    (A := A) (fun _ hw => (mem_filter.mp hw).2.2) hm hn

private theorem shrink_window (hm : 6 ≤ m) : 500*(m+1)^5 ≤ 16^m := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    have h := Nat.pow_le_pow_left (show 2*(m+1+1) ≤ 3*(m+1) by omega) 5
    rw [mul_pow,mul_pow] at h
    norm_num at h
    rw [pow_succ 16]
    omega

theorem poly_window (hn : 3^(256*m) ≤ N) : (m+1)^3 ≤ N := by
  calc
    _ ≤ (3^m)^3 := Nat.pow_le_pow_left (Nat.lt_pow_self (by decide)) _
    _ ≤ 3^(256*m) := by rw [← pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ N := hn

theorem few_window (hp : Function.Injective p) (h4 : FourFree p)
    (ht : During p A N B)
    (he : ∀ b ∈ B, m < #(earlier p W b))
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m)
    (hm : 6 ≤ m) (hn : 3^(256*m) ≤ N) :
    m*#B ≤ 4*N := by
  obtain ⟨n,hg,hb⟩ := budget_window hp h4 ht he hl hm hn
  have h1 : m*(N/m+1) ≤ 2*N := by
    have h := Nat.mul_div_le N m
    have hm' := (Nat.lt_pow_self (n := 256*m) (a := 3) (by decide)).trans_le hn
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have h2 : m*(n*(m+1)^2) ≤ N := by
    have h' : 500*m^3*(m+1)^2 ≤ 16^m := by
      have := Nat.mul_le_mul_right ((m+1)^2)
        (Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left (show m ≤ m+1 by omega) 3))
      exact this.trans (by convert shrink_window hm using 1;ring)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16^m by positivity)
    calc
      _ = (16^m*n)*(m*(m+1)^2) := by ring
      _ ≤ (500*m^2*N)*(m*(m+1)^2) := Nat.mul_le_mul_right _ hg
      _ = (500*m^3*(m+1)^2)*N := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h'
  have h3 : m*(m+1)^2 ≤ N :=
    le_trans (Nat.mul_le_mul_right _ (Nat.le_succ m)) (by
      rw [← pow_succ'];exact poly_window hn)
  have h' := Nat.mul_le_mul_left m hb
  nlinarith only [h1,h2,h3,h']

end Erdos195.Mirror

import Erdos195.MirrorTowers

/-!
# Small samples: count reflected pairs instead

A fixed positive fraction of successful mirrors consumes a linear
number of ordered pairs per centre. The midpoint uniquely determines
the centre. This part does not rely on progression avoidance.
-/

open Finset

namespace Erdos195.Mirror

open Runs

def saved (E : Finset ℤ) (b : ℤ) := #E-#(loss E b)

variable {p : Ranking} {B W : Finset ℤ} {s n H N O k m : ℕ}

theorem pairs (hu : ∀ b ∈ B, #(earlier p W b) ≤ n)
    (hs : ∀ b ∈ B, H ≤ s*saved (earlier p W b) b) :
    #B*H ≤ s*n^2 := by
  rcases B.eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  obtain ⟨v,hv,hmax⟩ := exists_max_image B p h0
  obtain ⟨u,hu',hmin⟩ := exists_min_image B (fun b => saved (earlier p W b) b) h0
  let E := earlier p W v
  let R (b : ℤ) (z : ℤ × ℤ) := z.1+z.2 = 2*b
  let _ : ∀ b z, Decidable (R b z) := fun b z => by unfold R;infer_instance
  let L := saved (earlier p W u) u
  have row (b : ℤ) (hb : b ∈ B) : L ≤ #((E ×ˢ E).filter (R b)) := by
    let F := earlier p W b
    have sub : F ⊆ E := nested W (hmax _ hb)
    have hv : L ≤ #(F \ loss F b) := by
      rw [card_sdiff_of_subset (show loss F b ⊆ F from filter_subset _ _)]
      exact hmin _ hb
    refine le_trans hv ?_
    apply card_le_card_of_injOn (fun a => (a,2*b-a))
    · intro a ha
      obtain ⟨ha,ha'⟩ := mem_sdiff.mp ha
      have hh : 2*b-a ∈ F := of_not_not fun h => ha' (mem_loss.mpr ⟨ha,h⟩)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨sub ha,sub hh⟩,
        show a+(2*b-a) = 2*b by omega⟩
    · intro a _ c _ he
      exact (Prod.mk.inj he).1
  have col (z : ℤ × ℤ) (_ : z ∈ E ×ˢ E) : #(B.filter (fun b => R b z)) ≤ 1 := by
    apply card_le_one.mpr
    intro b hb c hc
    have h1 : z.1+z.2 = 2*b := (mem_filter.mp hb).2
    have h2 : z.1+z.2 = 2*c := (mem_filter.mp hc).2
    omega
  have hh := double_count R row col
  rw [card_product,mul_one,← sq] at hh
  have h1 : #B*L ≤ n^2 := hh.trans (Nat.pow_le_pow_left (hu v hv) _)
  have hlo : H ≤ s*L := hs _ hu'
  nlinarith only [Nat.mul_le_mul_left (#B) hlo,Nat.mul_le_mul_left s h1]

theorem relative_pairs (hu : ∀ b ∈ B, #(earlier p W b) ≤ n)
    (he : ∀ b ∈ B, 0 < #(earlier p W b))
    (hs : ∀ b ∈ B, #(earlier p W b) ≤ s*saved (earlier p W b) b) :
    #B ≤ 4*s*n := by
  induction n using Nat.strong_induction_on generalizing B with
  | h n ih =>
    by_cases hn : n = 0
    · have h0 : B = ∅ := by
        apply eq_empty_of_forall_notMem
        intro b hb
        have := hu b hb
        have := he b hb
        omega
      simp [h0]
    let J := B.filter fun b => #(earlier p W b) ≤ n/2
    have sub : J ⊆ B := filter_subset _ _
    have hl := ih (n/2) (by omega) (B := J) (fun _ hb => (mem_filter.mp hb).2)
      (fun b hb => he b (sub hb)) (fun b hb => hs b (sub hb))
    have hh : #(B \ J)*n ≤ (2*s)*n^2 := by
      apply pairs (fun b hb => hu b (mem_sdiff.mp hb).1)
      intro b hb
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hb
      have h' : n/2 < #(earlier p W b) := lt_of_not_ge
        (fun h => h2 (mem_filter.mpr ⟨h1,h⟩))
      have := hs _ h1
      rw [mul_assoc]
      omega
    have hh' : #(B \ J) ≤ 2*s*n := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
      convert hh using 1
      ring
    rw [← card_sdiff_add_card_eq_card sub]
    nlinarith only [hl,hh',Nat.mul_le_mul_left s (show 2*(n/2) ≤ n by omega)]

/-- At every sample size, a deficit ≤m is exceptional unless almost
all eligible earlier points fail to have their mirrors. -/
theorem relative (hp : Function.Injective p) (h4 : FourFree p)
    (ht : During p O N B) (hm : 0 < m)
    (he : ∀ b ∈ B, 0 < #(earlier p W b))
    (hs : ∀ b ∈ B, #(earlier p W b) ≤ s*saved (earlier p W b) b)
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m)
    (hn : N ≤ m*9^k) :
    #B ≤ 32*s*m+3872*m*6^k := by
  let J := B.filter fun b => #(earlier p W b) ≤ 8*m
  have sub : J ⊆ B := filter_subset _ _
  have small := relative_pairs (B := J) (n := 8*m) (fun _ hb => (mem_filter.mp hb).2)
    (fun b hb => he b (sub hb)) (fun b hb => hs b (sub hb))
  have large : #(B \ J) ≤ 3872*m*6^k := by
    apply abundant hp (Event.Valid.of_free h4) (ht.sub sdiff_subset) hm _
      (fun b hb => hl b (mem_sdiff.mp hb).1) hn
    intro b hb
    obtain ⟨h,h'⟩ := mem_sdiff.mp hb
    exact (lt_of_not_ge fun hu => h' (mem_filter.mpr ⟨h,hu⟩)).le
  rw [← card_sdiff_add_card_eq_card sub]
  nlinarith only [small,large]

end Erdos195.Mirror

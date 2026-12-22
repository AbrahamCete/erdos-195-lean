import Erdos195.TrawlFall
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting return paths by their first fault

The fan can have many anchors of one parity and only *one* of
the other. This matters when all but one member of a large anchor
set lie on a long common branch of the dyadic tree.
-/

namespace Erdos195.Trawl
open Erdos195.RayMerge Finset

variable {q : Ray} {N j l y K : ℕ} {S H : Finset ℕ}

private theorem roots_size (i j k : ℕ) : (roots i j k).card ≤ 2 := by
  unfold roots
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  simp

private theorem branches_size (i j k : ℕ) : (branches i j k).card ≤ 4 := by
  unfold branches
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  simp

private theorem leads_size (i j k : ℕ) : (leads i j k).card ≤ 8 := by
  unfold leads
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  simp

private theorem union_bound {f : ℕ → Finset ℕ} (a : ∀ i, (f i).card ≤ K)
    (S : Finset ℕ) : (S.biUnion f).card ≤ S.card * K := by
  refine card_biUnion_le.trans ?_
  simpa only [smul_eq_mul] using
    sum_le_card_nsmul S (fun j => (f j).card) K (fun j _ => a j)

/-- Discard positions that are unusable for at least half the anchors. -/
def discard (S H : Finset ℕ) (f : ℕ → Finset ℕ) : Finset ℕ :=
  S.filter fun y => H.card ≤ 2*(H.filter fun j => y ∈ f j).card

private theorem swap (S H : Finset ℕ) (f : ℕ → Finset ℕ) :
    ∑ y ∈ S, (H.filter fun j => y ∈ f j).card =
      ∑ j ∈ H, (S.filter fun y => y ∈ f j).card := by
  simp only [card_eq_sum_ones, sum_filter]
  exact sum_comm

theorem discard_bound {f : ℕ → Finset ℕ} (s : H.Nonempty)
    (h : ∀ j ∈ H, (f j).card ≤ K) :
    (discard S H f).card ≤ 2*K := by
  let D := discard S H f
  have t : D.card * H.card ≤ 2 * (∑ y ∈ D, (H.filter fun j => y ∈ f j).card) := by
    rw [two_mul, ← sum_add_distrib, ← sum_const_nat (s := D) (f := fun _ => H.card) (fun _ _ => rfl)]
    exact sum_le_sum fun _ m => by simpa only [two_mul] using (mem_filter.mp m).2
  rw [swap] at t
  have u : (∑ j ∈ H, (D.filter fun y => y ∈ f j).card) ≤ H.card * K := by
    refine le_trans (sum_le_card_nsmul _ _ K (fun j g => ?_)) (by simp)
    exact (card_le_card fun _ e => (mem_filter.mp e).2).trans (h j g)
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr s)
  exact t.trans ((Nat.mul_le_mul_left 2 u).trans_eq
    (by rw [Nat.mul_comm H.card K, Nat.mul_assoc]))

def pool (N l : ℕ) : Finset ℕ :=
  (Icc (16*N) (800*N)).filter fun y => (y+l)%2 = 0

theorem pool_mem (d : j%2 ≠ l%2) : y ∈ pool N l ↔ Port N j y := by
  simp only [pool, mem_filter, mem_Icc, Port]
  omega

theorem pool_size (N l : ℕ) : N ≤ (pool N l).card := by
  refine le_trans (card_range N).ge ?_
  apply card_le_card_of_injOn (fun i => 16*N + 2*i + l%2)
  · intro i e
    have := mem_range.mp e
    change _ ∈ pool N l
    simp only [pool, mem_filter, mem_Icc]
    omega
  intro i _ j _ h
  dsimp at h
  omega

/-- If the heavy and auxiliary anchors have at most K faults each,
then there are at most 72K distinct heavy anchors. -/
theorem fan (a : Function.Injective q) (c : l < N) (b : ∀ j ∈ H, j < N)
    (d : ∀ j ∈ H, j%2 ≠ l%2) (u : ∀ j ∈ H, (faults q N j).card ≤ K)
    (v : (faults q N l).card ≤ K) : H.card ≤ 72*K := by
  by_contra! h
  have s : H.Nonempty := card_pos.mp (by omega)
  let f := fun j => (faults q N j).biUnion (roots j l)
  have size (j) (m : j ∈ H) : (f j).card ≤ 2*K :=
    (union_bound (roots_size j l) _).trans (by have := u j m; omega)
  let D := discard (pool N l) H f
  have r : D.card ≤ 4*K := by
    simpa only [← Nat.mul_assoc] using discard_bound (S := pool N l) s size
  have z : ((pool N l) \ D).Nonempty := by
    have k : H.card ≤ N := by
      simpa only [card_range] using
        card_le_card (t := range N) (fun j e => mem_range.mpr (b j e))
    by_contra v
    have sn : pool N l ⊆ D := fun _ g => by
      by_contra o
      exact v ⟨_,mem_sdiff.mpr ⟨g,o⟩⟩
    have := (pool_size N l).trans (card_le_card sn)
    omega
  obtain ⟨y,e,first⟩ := exists_min_image _ q z
  obtain ⟨inY,ok⟩ := mem_sdiff.mp e
  have hl : 2*(H.filter fun j => y ∈ f j).card < H.card :=
    lt_of_not_ge (fun bad => ok (mem_filter.mpr ⟨inY,bad⟩))
  let G := (faults q N l).biUnion (branches y l)
  let B := D.biUnion (leads y l)
  have g : G.card ≤ 4*K := (union_bound (branches_size y l) _).trans (by omega)
  have w : B.card ≤ 32*K := (union_bound (leads_size y l) _).trans (by omega)
  have sub : H ⊆ (H.filter fun j => y ∈ f j) ∪ (G ∪ B) := by
    intro j i
    by_cases t : y ∈ f j
    · exact mem_union_left _ (mem_filter.mpr ⟨i,t⟩)
    by_cases o : j ∈ G
    · exact mem_union_right _ (mem_union_left _ o)
    have clear : Clear q N j l y :=
      ⟨fun m p e => t (mem_biUnion.mpr ⟨m,p,e⟩),
       fun m p e => o (mem_biUnion.mpr ⟨m,p,e⟩)⟩
    obtain ⟨x,p,m,n⟩ := jump a (b _ i) c (d _ i) ((pool_mem (d _ i)).mp inY) clear
    have xd : x ∈ D := by
      by_contra k
      exact m.not_ge (first x (mem_sdiff.mpr ⟨(pool_mem (d _ i)).mpr p,k⟩))
    exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨_,xd,n⟩))
  have k := (card_le_card sub).trans (card_union_le _ _)
  have t := card_union_le G B
  omega

end Erdos195.Trawl

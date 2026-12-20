import Erdos195.WakeEpoch

/-! # A large normalized load puts many turns on a single line -/

namespace Erdos195.Wake
open Tide Chord Beacon Finset

variable {p : Ranking} {I : Finset ℕ} {n K j : ℕ}

private theorem heaviest (A : Finset ℤ) (j : ℕ) :
    ∃ r : ℤ, ∃ E ⊆ A, (∀ x ∈ E, x%(2^j) = r) ∧ A.card ≤ 2^j*E.card := by
  let R := Ico (0:ℤ) (2^j)
  let F (r : ℤ) := A.filter fun x => x%(2^j) = r
  have he : A.card = ∑ r ∈ R, (F r).card := by
    refine card_eq_sum_card_fiberwise (f := fun x => x%(2^j)) ?_
    intro x _
    exact mem_Ico.mpr ⟨Int.emod_nonneg _ (by positivity),Int.emod_lt_of_pos _ (by positivity)⟩
  have hR : R.card = 2^j := by
    simp only [R,Int.card_Ico,sub_zero]
    rw [show (2:ℤ)^j = ((2^j:ℕ):ℤ) by push_cast; rfl,Int.toNat_natCast]
  have hn : R.Nonempty := ⟨0,mem_Ico.mpr ⟨le_rfl,by positivity⟩⟩
  obtain ⟨r,_,h⟩ := exists_max_image R (fun x => (F x).card) hn
  refine ⟨r,F r,filter_subset _ _,fun _ hx => (mem_filter.mp hx).2,?_⟩
  rw [he,← hR]
  exact sum_le_card_nsmul _ _ _ h

theorem fullest (p : Ranking) (I : Finset ℕ) (hn : 0 < n) :
    ∃ j < n, ∃ r : ℤ, ∃ E ⊆ points p I j,
      (∀ x ∈ E, x%(2^j) = r) ∧ load p I n ≤ (n:ℝ)*E.card := by
  let f (j : ℕ) := ((points p I j).card:ℝ) / 2^j
  obtain ⟨j,hj,h⟩ := exists_max_image (range n) f (nonempty_range_iff.mpr hn.ne')
  obtain ⟨r,E,he,hr,hc⟩ := heaviest (points p I j) j
  have hm : f j ≤ E.card := by
    unfold f
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast hc
  refine ⟨j,mem_range.mp hj,r,E,he,hr,?_⟩
  have ht := sum_le_card_nsmul (range n) f (E.card:ℝ) (fun u hu => (h u hu).trans hm)
  rw [card_range,nsmul_eq_mul] at ht
  exact ht

theorem pack (hp : Function.Injective p) (h : RayFree p)
    (I : Finset ℕ) (hn : 0 < n) :
    ∃ j < n, ∃ r : ℤ, ∃ E : Finset ℤ,
      (∀ x ∈ E, x%(2^j) = r ∧ ∃ k ∈ I, (2:ℤ)^k ≤ x ∧ x ≤ 9*2^k) ∧
      Mono p (2^j) E ∧ DisjointAt (2^j) E ∧ load p I n ≤ 2*(n:ℝ)*E.card := by
  obtain ⟨j,hj,r,A,ha,hr,hc⟩ := fullest p I hn
  obtain ⟨E,he,hm,hl⟩ := select_turns hp A
    (fun x hx => (mem_points.mp (ha hx)).2) (by positivity)
  have size := mul_le_mul_of_nonneg_left (show (A.card:ℝ) ≤ 2*E.card by exact_mod_cast hl)
    (show (0:ℝ) ≤ n by positivity)
  refine ⟨j,hj,r,E,fun x hx => ⟨hr x (he hx),(mem_points.mp (ha (he hx))).1⟩,hm,
    hm.disjoint h (by positivity) ?_,by linarith⟩
  intro x hx
  obtain ⟨k,_,hl,_⟩ := (mem_points.mp (ha (he hx))).1
  exact le_trans (by positivity) hl

theorem bounded (h : AtNodes (Few K) p) (I : Finset ℕ) (n : ℕ) :
    load p I n ≤ (n:ℝ)*K := by
  by_cases hn : 0 < n
  · obtain ⟨j,_,r,E,he,hr,hc⟩ := fullest p I hn
    obtain ⟨A,ha,hm⟩ := h j r
    have eq (x : ℤ) (hx : x ∈ E) : 2^j*(x/2^j)+r = x := by
      rw [← hr x hx,add_comm]
      exact Int.emod_add_mul_ediv _ _
    have hl : E.card ≤ A.card := by
      apply card_le_card_of_injOn (fun x => x/2^j)
      · intro x hx
        have ht := (mem_points.mp (he hx)).2
        apply hm
        unfold Turn Fast zoom
        rw [eq x hx,show 2^j*(x/2^j+1)+r=x+2^j by linarith [eq x hx],
          show 2^j*(x/2^j+1+1)+r=x+2^j+2^j by linarith [eq x hx]]
        exact ht
      · intro x hx y hy e
        change x/2^j=y/2^j at e
        have hx' := eq x hx
        rw [e,eq y hy] at hx'
        exact hx'.symm
    exact hc.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (hl.trans ha)) (by positivity))
  · simp [show n=0 by omega,load]

end Erdos195.Wake

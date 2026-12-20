import Erdos195.ParallelJumps

/-! # Finding one interval free of jumps for a whole band of steps -/

namespace Erdos195.Parallel

open Torrent Finset

def Reach (M U V : ℤ) (Q : ℕ) :=
  5*M+1 + ((V+1-U)*Q+1)*(Wide V+1) + 2*V

variable {p : Ranking} {R : RelationZ} {n Q : ℕ} {M U V : ℤ}

private theorem pick {S : Finset ℤ} {W : ℤ} (hW : 0 ≤ W) (X : ℤ)
    (N : ℕ) (hn : S.card ≤ N) :
    ∃ B, X ≤ B ∧ B+W < X+((N:ℤ)+1)*(W+1) ∧ ∀ x ∈ S, ¬ (B ≤ x ∧ x ≤ B+W) := by
  let L (i : ℕ) := X+(i:ℤ)*(W+1)
  have step (i j : ℕ) (h : i < j) : L i+W < L j := by
    have := mul_le_mul_of_nonneg_right (show (i:ℤ)+1 ≤ j by omega)
      (show 0 ≤ W+1 by omega)
    unfold L
    linarith
  by_contra! h
  have hits (i : ℕ) (hi : i ∈ range (N+1)) :
      ∃ x ∈ S, L i ≤ x ∧ x ≤ L i+W := by
    apply h
    · have := mul_nonneg (Int.natCast_nonneg i) (show 0 ≤ W+1 by omega)
      unfold L
      omega
    · simpa only [L,Nat.cast_add,Nat.cast_one] using step i (N+1) (mem_range.mp hi)
  choose! f hf hL hR using hits
  have he : Set.InjOn f ↑(range (N+1)) := by
    intro i hi j hj h
    rcases lt_trichotomy i j with ht | ht | ht
    · have := step i j ht
      have := hR _ hi
      have := hL _ hj
      omega
    · exact ht
    · have := step j i ht
      have := hR _ hj
      have := hL _ hi
      omega
  have := card_le_card_of_injOn f (s := range (N+1)) (t := S) (fun _ hi => hf _ hi) he
  rw [card_range] at this
  omega

theorem quiet (hM : 0 < M) (hU : 0 < U) (hv : U ≤ V)
    (hb : ∀ x, p x < n → -M ≤ x ∧ x ≤ M)
    (hs : ∀ h, U ≤ h → h ≤ V → Few Q (Witness p n R M (Reach M U V Q) h)) :
    ∃ B, 5*M < B ∧ B+Wide V+2*V ≤ Reach M U V Q ∧ Stable R U V B := by
  classical
  let W := Reach M U V Q
  let A (h : ℤ) := (Icc (-5*M) W).filter (Witness p n R M W h)
  let S := (Icc U V).biUnion A
  let N := (Icc U V).card * Q
  have hn : S.card ≤ N := by
    have hm (h : ℤ) (hh : h ∈ Icc U V) : (A h).card ≤ Q :=
      (hs _ (mem_Icc.mp hh).1 (mem_Icc.mp hh).2).bound _ (fun _ hx => (mem_filter.mp hx).2)
    exact card_biUnion_le.trans (by simpa only [sum_const,smul_eq_mul] using sum_le_sum hm)
  have hN : (N:ℤ) = (V+1-U)*Q := by
    unfold N
    rw [Int.card_Icc,Nat.cast_mul,Int.toNat_of_nonneg (by omega)]
  have hw : 0 ≤ Wide V := by unfold Wide; nlinarith
  obtain ⟨B,hB,hB',he⟩ := pick hw (5*M+1) N hn
  rw [hN] at hB'
  have he' : B+Wide V+2*V ≤ W := by unfold W Reach; omega
  refine ⟨B,by omega,he',?_⟩
  have hi (x : ℤ) (hx : M < x) : n ≤ p x := le_of_not_gt (fun h => hx.not_ge (hb _ h).2)
  intro h hu hv x hx hx' hh
  apply he x _ ⟨hx,hx'⟩
  refine mem_biUnion.mpr ⟨h,mem_Icc.mpr ⟨hu,hv⟩,mem_filter.mpr ⟨mem_Icc.mpr
    ⟨by omega,by omega⟩,by omega,by omega,hi _ (by omega),hi _ (by omega),
    hi _ (by omega),hh⟩⟩

end Erdos195.Parallel

import Erdos195.RunFixed

/-! # Two substantial nested prefixes have commensurable run lengths

Pigeonhole simultaneously on the two run endpoints and the sum of
the two lattice offsets. A collision makes *both* offsets close, since
they move in the same direction. No bound on absolute values is needed.
-/

open Finset

namespace Erdos195.Runs

def Aligned (d e : ℤ) (L : ℕ) : Prop :=
  ∃ i j : ℤ, (1 ≤ i ∧ i ≤ L) ∧ (1 ≤ j ∧ j ≤ L) ∧ d*i = e*j

private theorem close {L D i j r t : ℕ} (hL : 0 < L)
    (hi : i < j) (hr : r < t) (h1 : (i+r)/L = D) (h2 : (j+t)/L = D) :
    (j:ℤ)-i ≤ L ∧ (t:ℤ)-r ≤ L := by
  have hh := Nat.div_mul_le_self (i+r) L
  rw [h1] at hh
  have hl := Nat.mod_add_div (j+t) L
  rw [h2,mul_comm L D] at hl
  have hm := Nat.mod_lt (j+t) hL
  omega

private theorem parallel {d e x y A B : ℤ} {i j r t L : ℕ}
    (hd : 0 < d) (he : 0 < e) (hL : 0 < L) (hxy : y < x)
    (hx : x = A-d*i) (hy : y = A-d*j)
    (hx' : x = B-e*r) (hy' : y = B-e*t)
    (h : (i+r)/L = (j+t)/L) : Aligned d e L := by
  have hi : i < j := by
    by_contra!
    have := mul_le_mul_of_nonneg_left (show (j:ℤ) ≤ i by omega) hd.le
    omega
  have hr : r < t := by
    by_contra!
    have := mul_le_mul_of_nonneg_left (show (t:ℤ) ≤ r by omega) he.le
    omega
  have hh := close hL hi hr h rfl
  refine ⟨(j:ℤ)-i,(t:ℤ)-r,by omega,by omega,?_⟩
  rw [mul_sub,mul_sub]
  omega

theorem aligned_or_small {S U : Finset ℤ} {d e : ℤ} {N K L : ℕ}
    (hd : 0 < d) (he : 0 < e) (hL : 0 < L) (sub : S ⊆ U) (cap : #U ≤ N)
    (hs : #(rim S d) ≤ K) (hu : #(rim U e) ≤ K) :
    Aligned d e L ∨ #S ≤ K*K*(2*N/L+1) := by
  classical
  have left (x : ℤ) (hx : x ∈ S) :
      ∃ (A : ℤ) (i : ℕ), A ∈ rim S d ∧ i < N ∧ x = A-d*i := by
    obtain ⟨A,hA,i,hi,hx',_⟩ := reaches hd.ne' hx
    exact ⟨A,i,hA,hi.trans_le ((card_le_card sub).trans cap),hx'⟩
  have right (x : ℤ) (hx : x ∈ S) :
      ∃ (B : ℤ) (r : ℕ), B ∈ rim U e ∧ r < N ∧ x = B-e*r := by
    obtain ⟨B,hB,r,hr,hx',_⟩ := reaches he.ne' (sub hx)
    exact ⟨B,r,hB,hr.trans_le cap,hx'⟩
  choose! A i hA using left
  choose! B r hB using right
  let cells := (rim S d ×ˢ rim U e) ×ˢ range (2*N/L+1)
  let code (x : ℤ) := ((A x,B x),(i x+r x)/L)
  have hc : #cells ≤ K*K*(2*N/L+1) := by
    simp only [cells,card_product,card_range]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hs hu)
  by_cases small : #S ≤ K*K*(2*N/L+1)
  · exact Or.inr small
  left
  have ok : Set.MapsTo code (↑S) (↑cells) := by
    intro x hx
    obtain ⟨ha,hi,_⟩ := hA x hx
    obtain ⟨hb,hr,_⟩ := hB x hx
    exact mem_product.mpr ⟨mem_product.mpr ⟨ha,hb⟩,mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))⟩
  obtain ⟨x,hx,y,hy,hne,heq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (hc.trans_lt (lt_of_not_ge small)) ok
  have step (x y : ℤ) (hx : x ∈ S) (hy : y ∈ S) (hxy : y < x)
      (heq : code x = code y) : Aligned d e L := by
    simp only [code,Prod.mk.injEq] at heq
    have h1 := (hA x hx).2.2
    have h2 := (hB x hx).2.2
    rw [heq.1.1] at h1
    rw [heq.1.2] at h2
    exact parallel hd he hL hxy h1 (hA y hy).2.2 h2 (hB y hy).2.2 heq.2
  rcases hne.lt_or_gt with h | h
  · exact step y x hy hx h heq.symm
  · exact step x y hx hy h heq

end Erdos195.Runs

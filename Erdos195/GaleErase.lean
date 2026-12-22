import Erdos195.GaleFit

/-! # Charging a forbidden step only for the missing lower bound -/

namespace Erdos195.Gale
open Erdos195.Squall Finset

variable {p : Ranking} {X T k D m B s n : ℕ} {R : Finset Tile} {E W : Finset ℕ}

/-- A removed column need not be charged for its actual cardinality;
the required per-mesh lower bound is enough. -/
theorem erasure (h : Serves R D s) (b : Bounded R k) (hd : 0 < D) (W : Finset ℕ) :
    D*(s+1) ≤ k*(#{a ∈ R | a.2 ∉ W}+(s+1)*#W) := by
  let G := R.filter fun a => a.2 ∉ W
  let B := W ∩ R.image Prod.snd
  let S := G ∪ (range (s+1) ×ˢ B)
  have size : S.card ≤ G.card+(s+1)*W.card := by
    refine (card_union_le ..).trans ?_
    rw [card_product,card_range]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_card inter_subset_left)) _
  apply le_trans _ (Nat.mul_le_mul_left k size)
  apply yield_count (f := Prod.snd) hd
  · intro a ha
    rcases mem_union.mp ha with g|g
    · exact b _ (mem_filter.mp g).1
    obtain ⟨i,hi,he⟩ := mem_image.mp (mem_inter.mp (mem_product.mp g).2).2
    exact he ▸ b i hi
  intro d lo hi
  obtain ⟨V,hv,hc,_,hh⟩ := h.at_mesh d lo hi
  by_cases hw : ∃ a ∈ V, a.2 ∈ W
  · obtain ⟨a,ha,hw'⟩ := hw
    have hm : a.2 ∈ B := mem_inter.mpr ⟨hw',mem_image_of_mem Prod.snd (hv ha)⟩
    have co : range (s+1) ×ˢ ({a.2} : Finset ℕ) ⊆ S.filter fun a => d ∣ a.2 := by
      intro i hi'
      obtain ⟨h₁,h₂⟩ := mem_product.mp hi'
      have e := mem_singleton.mp h₂
      refine mem_filter.mpr ⟨mem_union_right _ (mem_product.mpr ⟨h₁,?_⟩),?_⟩
      · rwa [e]
      · rw [e];exact hh _ ha
    simpa only [card_product,card_range,card_singleton,mul_one] using card_le_card co
  push Not at hw
  exact Nat.le_trans hc (card_le_card fun i hi' => mem_filter.mpr
    ⟨mem_union_left _ (mem_filter.mpr ⟨hv hi',hw _ hi'⟩),hh _ hi'⟩)

/-- One convenient choice of mesh interval places both site and step
erasures on the same budget. -/
def base (k n : ℕ) := 4*(k+4)*n

def Rich (p : Ranking) (X T k n : ℕ) :=
  ∀ E W : Finset ℕ, E.card ≤ n → W.card ≤ n →
    let G := fun a : Tile => Within p X T (base k n) (X/4) a ∧ a.2 ∉ W
    (∃ S : Finset Tile, S.card=n+1 ∧ Pack S E G ∧ Set.InjOn Prod.snd (S : Set Tile)) ∧
    3*n*(n+1) ≤ #{a ∈ pile p X T (base k n) (X/4) E | a.2 ∉ W}

theorem Dip.rich (h : Dip p T (2^k) B) (hp : Function.Injective p)
    (h4 : Span.Protected p (↑(2^k:ℕ))) (hb : 0 < B) (hu : B ≤ guard k+2) (hn : 0 < n)
    (v : Fits (2^k) k B (base k n)) :
    Rich p (2^k) T k n := by
  have hd : 0 < base k n := by unfold base;positivity
  obtain ⟨m,q,_,ht,hh⟩ := v.band hb hd hu
  have hH := (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    (by rw [mul_comm];exact hh : 2*(guard k+1)*(base k n*m)*4 ≤ 2^k)
  intro E W he hw
  have ht' : B*k*(2*guard k+2)*(E.card+3*(3*n)) ≤ 120*(base k n*m) := by
    have hu' := Nat.mul_le_mul_left (B*k*(2*guard k+2))
      (show E.card+3*(3*n) ≤ 10*n by omega)
    apply hu'.trans
    unfold base
    have h₀ : 10*B*(2*guard k+2) ≤ 120*4*m := by linarith only [ht,hb]
    calc
      _ = (10*B*(2*guard k+2))*k*n := by ring
      _ ≤ (120*4*m)*(k+4)*n := by gcongr;omega
      _ = _ := by ring
  have hw' : (k+4)*(W.card+n) < base k n := by
    unfold base
    rw [show 4*(k+4)*n=(k+4)*(4*n) by ring]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  refine ⟨h.rainbow hp h4 hb q hH ht' hw',?_⟩
  have ht'' : B*k*(2*guard k+2)*(E.card+3*n) ≤ 120*(base k n*m) :=
    (Nat.mul_le_mul_left _ (by omega)).trans ht'
  have r := erasure (h.serves hp h4 hb q hH ht'') (pile.bounded p k T _ _ E) hd W
  unfold base at r ⊢
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k+4 by omega)
  linarith only [r,Nat.mul_le_mul_left ((k+4)*(n+1)) hw]

end Erdos195.Gale

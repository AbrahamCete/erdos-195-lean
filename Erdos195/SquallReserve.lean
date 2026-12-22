import Erdos195.SquallPopular

/-! # The joint step spectrum and multiplicity bound -/

namespace Erdos195.Squall
open Finset

open scoped Classical in
/-- All surviving triples at steps already carrying more than m
pairwise vertex-disjoint such triples. -/
noncomputable def reserve (p : Ranking) (X P D B m : ℕ) (E : Finset ℕ) :=
  ((Icc X (10*X)) ×ˢ Icc 1 (10*X)).filter fun a =>
    Live p X P D B a ∧ Disjoint (sites a) E ∧ Popular p X P D B m E a.2

/-- All meshes d in (D,2D] are serviced by disjoint subfamilies. -/
structure Serves (R : Finset Tile) (D s : ℕ) : Prop where
  at_mesh : ∀ d : ℕ, D < d → d ≤ 2*D →
    ∃ V ⊆ R, s < V.card ∧ (V : Set Tile).PairwiseDisjoint sites ∧ ∀ a ∈ V, d ∣ a.2

variable {p : Ranking} {X P D B k s m Q : ℕ} {a : Tile} {E : Finset ℕ} {R : Finset Tile}

theorem mem_reserve : a ∈ reserve p X P D B m E ↔
    Live p X P D B a ∧ Disjoint (sites a) E ∧ Popular p X P D B m E a.2 := by
  classical
  rw [reserve,mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨⟨⟨ha,hb,hc,_⟩,_⟩,_⟩
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha,by omega⟩,mem_Icc.mpr ⟨hc,by omega⟩⟩

theorem Pulse.serves (h : Pulse p (2^k) B) (hp : Function.Injective p)
    (h4 : Far p (2^k)) (hb : 0 < B) (hz : 0 < P) (hd : 0 < D)
    (hf : Room (2^k) P (2*D) B) (hq : Allows (2^k) P D B Q)
    (e : k*(E.card+3*(s+Q*m)) ≤ P*D) :
    Serves (reserve p (2^k) P D B m E) D s := by
  constructor
  intro d lo hi
  obtain ⟨V,hv,hp',hh⟩ := h.popular hp h4 hb hz hd hf hq e lo hi
  exact ⟨V,fun i hi' => mem_reserve.mpr ⟨hp'.valid i hi',hp'.clear i hi',(hh i hi').2⟩,
    hv,hp'.separate,fun i hi' => (hh i hi').1⟩

def Bounded (R : Finset Tile) (k : ℕ) :=
  ∀ a ∈ R, 0 < a.2 ∧ a.2 ≤ 2^k

theorem reserve.bounded (p : Ranking) (k P D B m : ℕ) (E : Finset ℕ) :
    Bounded (reserve p (2^k) P D B m E) (k+4) := by
  intro a ha
  obtain ⟨_,hh,pos,_⟩ := (mem_reserve.mp ha).1.1
  rw [pow_add,show (2:ℕ)^4=16 by decide]
  exact ⟨pos,by omega⟩

theorem Serves.volume (v : Serves R D s) (h : Bounded R k) (hd : 0 < D) :
    D*(s+1) ≤ k*R.card := by
  apply yield_count hd h
  intro d lo hi
  obtain ⟨V,hs,hh,_,hw⟩ := v.at_mesh d lo hi
  exact hh.trans_le (card_le_card (fun i hi' => mem_filter.mpr ⟨hs hi',hw _ hi'⟩))

theorem Serves.steps (v : Serves R D s) (h : Bounded R k) (hd : 0 < D) :
    D ≤ k*(R.image Prod.snd).card := by
  have sm (i) (hi : i ∈ R.image Prod.snd) : 0 < id i ∧ id i ≤ 2^k := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact h a ha
  rw [←mul_one D]
  apply yield_count hd sm
  intro d lo hi
  obtain ⟨V,hs,hh,_,hw⟩ := v.at_mesh d lo hi
  obtain ⟨a,ha⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hh)
  exact card_pos.mpr ⟨a.2,mem_filter.mpr ⟨mem_image_of_mem _ (hs ha),hw a ha⟩⟩

theorem Pulse.spectrum (h : Pulse p (2^k) B) (hp : Function.Injective p)
    (h4 : Far p (2^k)) (hb : 0 < B) (hz : 0 < P) (hd : 0 < D)
    (hf : Room (2^k) P (2*D) B) (hq : Allows (2^k) P D B Q)
    (e : k*(E.card+3*(s+Q*m)) ≤ P*D) :
    let R := reserve p (2^k) P D B m E
    D*(s+1) ≤ (k+4)*R.card ∧ D ≤ (k+4)*(R.image Prod.snd).card := by
  have v := h.serves hp h4 hb hz hd hf hq e
  have g := reserve.bounded p k P D B m E
  exact ⟨v.volume g hd,v.steps g hd⟩

end Erdos195.Squall

import Erdos195.SquallFresh

/-! # Vertex-disjoint matchings with stride capacities -/

namespace Erdos195.Squall
open Finset

def Cap (S : Finset Tile) (b : ℕ) := ∀ t : ℕ, #{a ∈ S | a.2=t} ≤ b

variable {R S : Finset Tile} {E W : Finset ℕ} {a : Tile} {g : Tile → Prop}
  {k D s b n u : ℕ}

theorem toll (S : Finset Tile) : (S.biUnion sites).card ≤ 3*S.card := by
  calc
    _ ≤ ∑ a ∈ S, (sites a).card := card_biUnion_le
    _ ≤ ∑ _ ∈ S, 3 := sum_le_sum fun _ _ =>
      (card_insert_le ..).trans (Nat.succ_le_succ card_le_two)
    _ = _ := by simp [mul_comm]

theorem Pack.add (v : Pack S E g) (ha : g a) (hv : Disjoint (sites a) (E ∪ S.biUnion sites)) :
    a ∉ S ∧ Pack (insert a S) E g := by
  obtain ⟨h₁,h₂⟩ := disjoint_union_right.mp hv
  have hh : Pack S (E ∪ sites a) g := by
    refine ⟨v.valid,?_,v.separate⟩
    intro b hb
    exact disjoint_union_right.mpr ⟨v.clear b hb,h₂.symm.mono_left
      (fun _ hx => mem_biUnion.mpr ⟨b,hb,hx⟩)⟩
  exact hh.join ha h₁

def fullSteps (S : Finset Tile) (b : ℕ) :=
  (S.image Prod.snd).filter fun t => b ≤ #{a ∈ S | a.2=t}

theorem fullSteps.cost (S : Finset Tile) (b : ℕ) :
    b*(fullSteps S b).card ≤ S.card := by
  calc
    _ = ∑ _ ∈ fullSteps S b, b := by simp [mul_comm]
    _ ≤ ∑ t ∈ fullSteps S b, #{a ∈ S | Prod.snd a = t} := by
      exact sum_le_sum fun _ hi => (mem_filter.mp hi).2
    _ ≤ _ := by rw [sum_card_fiberwise_eq_card_filter];exact card_filter_le ..

theorem Cap.add (h : Cap S b) (hb : 0 < b) (hf : a.2 ∉ fullSteps S b) :
    Cap (insert a S) b := by
  intro t
  rw [filter_insert]
  split
  · next e =>
    apply (card_insert_le ..).trans
    by_contra! hbad
    obtain ⟨c,hc⟩ := card_pos.mp (hb.trans_le (show b ≤ #{i ∈ S | i.2=t} by omega))
    obtain ⟨hc,eq⟩ := mem_filter.mp hc
    exact hf (mem_filter.mpr ⟨mem_image.mpr ⟨c,hc,eq.trans e.symm⟩,by rw [e];omega⟩)
  · exact h t

theorem Serves.capped (v : Serves R D s) (h : Bounded R k) (hd : 0 < D)
    (hb : 0 < b) (hf : E.card+3*(u-1) ≤ s) (hw : k*(W.card+n) < D) (hc : u ≤ b*(n+1)) :
    ∃ S : Finset Tile, S.card=u ∧ Pack S E (fun a => a ∈ R ∧ a.2 ∉ W) ∧ Cap S b := by
  induction u with
  | zero => exact ⟨∅,rfl,⟨by simp,by simp,by simp⟩,by simp [Cap]⟩
  | succ u ih =>
    obtain ⟨S,hu,vS,hs⟩ := ih (by omega) (by omega)
    have ht : (E ∪ S.biUnion sites).card ≤ s := (card_union_le ..).trans (by
      have := toll S;omega)
    have hh : (fullSteps S b).card ≤ n := by
      by_contra! bad
      have := (Nat.mul_le_mul_left b (show n+1 ≤ _ from bad)).trans (fullSteps.cost S b)
      omega
    have hh' : k*(W ∪ fullSteps S b).card < D := by
      apply lt_of_le_of_lt _ hw
      exact Nat.mul_le_mul_left _ ((card_union_le ..).trans (Nat.add_le_add_left hh _))
    obtain ⟨a,ha,h₁,h₂⟩ := v.fresh h hd ht hh'
    rw [mem_union,not_or] at h₂
    obtain ⟨h₃,h₄⟩ := vS.add ⟨ha,h₂.1⟩ h₁
    exact ⟨insert a S,by rw [card_insert_of_notMem h₃,hu],h₄,hs.add hb h₂.2⟩

end Erdos195.Squall

import Erdos195.MirrorLinear

/-!
# An unconditional lower bound on transversal size

The order of all of ℤ is now arbitrary. If a set R meets every ordered
triple centred in a time window, delete R from the entire history up
to the end of the window. Every remaining centre has deficit at most
|R|, and every four reaching the window by its second point is absent.
-/

open Finset

namespace Erdos195.Mirror

open Runs

def Hits (p : Ranking) (O N : ℕ) (R : Finset ℤ) : Prop :=
  ∀ a b, O ≤ p b → p b < O+N → p a < p b → p b < p (2*b-a) →
    a ∈ R ∨ b ∈ R ∨ 2*b-a ∈ R

variable {p : Ranking} {B R : Finset ℤ} {O N k m : ℕ}

private theorem Hits.safe (hh : Hits p O N R) (hp : Function.Injective p)
    (ht : During p O N B) :
    Event.Valid p (old hp (O+N) \ R) B := by
  intro t ht' a b ha hb hc _ hh' h1 h2 _
  obtain ⟨hb1,hb2⟩ := mem_sdiff.mp hb
  have h := hh a b ((ht t ht').1.trans hh') (mem_old.mp hb1) h1 h2
  exact (mem_sdiff.mp hc).2 ((h.resolve_left (mem_sdiff.mp ha).2).resolve_left hb2)

private theorem Hits.low (hh : Hits p O N R) (hp : Function.Injective p)
    (b : ℤ) (hb : b ∉ R) (ht : O ≤ p b) (hu : p b < O+N) :
    #(loss (earlier p (old hp (O+N) \ R) b) b) ≤ #R := by
  apply card_le_card_of_injOn (fun a => 2*b-a)
  · intro a ha
    obtain ⟨ha,hf⟩ := mem_loss.mp ha
    obtain ⟨ha,he⟩ := mem_earlier.mp ha
    rcases lt_or_ge (p b) (p (2*b-a)) with h | h
    · exact ((hh a b ht hu he h).resolve_left (mem_sdiff.mp ha).2).resolve_left hb
    · have h' : p (2*b-a) < p b := lt_of_le_of_ne h (fun hn =>
        he.ne (congrArg p (by have := hp hn;omega)))
      exact of_not_not fun h0 => hf (mem_earlier.mpr
        ⟨mem_sdiff.mpr ⟨mem_old.mpr (h'.trans hu),h0⟩,h'⟩)
  · intro x _ y _ he
    change 2*b-x = 2*b-y at he
    omega

/-- Deleting a transversal can only leave a power-small set of indices
in the window, measured against the transversal size. -/
theorem Hits.bound (hh : Hits p O N R) (hp : Function.Injective p)
    (ht : During p O N B) (hm : 0 < m) (hr : #R ≤ m) (hn : N ≤ m*9^k) :
    #B ≤ #R+4000*m*6^k := by
  have sub : B \ R ⊆ old hp (O+N) \ R := by
    intro b hb
    obtain ⟨hb1,hb2⟩ := mem_sdiff.mp hb
    exact mem_sdiff.mpr ⟨mem_old.mpr (ht b hb1).2,hb2⟩
  have hd := ht.sub (show B \ R ⊆ B from sdiff_subset)
  have hl (b : ℤ) (hb : b ∈ B \ R) :
      #(loss (earlier p (old hp (O+N) \ R) b) b) ≤ m :=
    (hh.low hp b (mem_sdiff.mp hb).2 (hd b hb).1 (hd b hb).2).trans hr
  have h := finite_window hp (hh.safe hp hd) sub hd hm hl hn
  have := card_le_card_sdiff_add_card (s := B) (t := R)
  omega

/-- No avoidance assumption. The centre, not necessarily either end,
must be visited in the prescribed time window. -/
theorem Hits.price {f : ℕ ≃ ℤ} (hh : Hits f.symm O N R)
    (hn : 9^24 ≤ N) :
    N < 9^24*#R := by
  by_contra! h
  obtain ⟨m,hm,hlo,hhi⟩ := block_size hn
  have hr : #R ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 9^24 by positivity)
    rw [mul_comm _ m]
    exact h.trans hlo
  have ht : During f.symm O N ((Ico O (O+N)).image f) := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    rw [f.symm_apply_apply]
    exact mem_Ico.mp hi
  have hi := hh.bound f.symm.injective ht hm hr hlo
  rw [card_image_of_injective _ f.injective,Nat.card_Ico] at hi
  norm_num at hi hhi
  omega

end Erdos195.Mirror

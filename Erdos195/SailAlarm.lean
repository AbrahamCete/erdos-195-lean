import Erdos195.SailVeil

/-!
# An exact-cell packet tariff on the spine

The whole clock can be arbitrary: the mask also covers the cells of
odd multiples which would defeat the four-progression guard.
-/

namespace Erdos195.Sail
open Chord Tide Surf Beacon Finset

def Pile (w : Board) (i k : ℕ) (x : ℤ) :=
  ∃ E : Finset ℤ, 2^k ≤ E.card ∧ ∀ y ∈ E,
    Band w.lo w.hi y ∧ Turn w.p (2^i) y ∧ 2^i ∣ y-x

def Signal (w : Board) (i k : ℕ) (x : ℤ) := Pile w i k x ∨ Crash w i x

def Alarm (w : Board) (Z : Stop) (a : ℕ → ℕ) (n : ℕ) :=
  ∀ i ≤ n, ∀ x, Signal w i (a i) x → Z.mark i x

variable {w : Board} {Z : Stop} {a : ℕ → ℕ} {n i k : ℕ} {x r : ℤ}

theorem Pile.up (h : Pile (w.down r) i k x) : Pile w (i+1) k (2*x+r) := by
  obtain ⟨E,he,h⟩ := h
  refine ⟨E.image (2*·+r),?_,?_⟩
  · rw [card_image_of_injective _ (by intro u v e;dsimp at e;omega)]
    exact he
  intro u hu
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  obtain ⟨b,t,z,hz⟩ := h _ hv
  refine ⟨(w.band ..).mp b,lift_turn t,z,?_⟩
  rw [pow_succ',mul_assoc,←hz];ring

theorem Signal.up (h : Signal (w.down r) i k x) : Signal w (i+1) k (2*x+r) :=
  h.imp Pile.up Crash.up

theorem Alarm.down (h : Alarm w Z a (n+1)) (r : ℤ) :
    Alarm (w.down r) (Z.part 1 r) (fun i => a (i+1)) n := by
  intro i hi x he
  rw [Stop.part_mark,pow_one,Nat.add_comm]
  exact h _ (by omega) _ he.up

theorem Alarm.guard (h : Alarm w Z a n) (hs : 2*Z.size < 1) : Guard w.p w.lo w.hi 2 :=
  Sail.guard (n := n) (fun i hi x hx => h i hi x (.inr hx)) hs

theorem Alarm.root (h : Alarm w Z a n) (hs : Z.size < 1) :
    (w.starts 1).card < 2^(a 0) := by
  by_contra! hbad
  have hw : Z.mark 0 0 := by
    refine h _ (Nat.zero_le n) _ (.inl ⟨w.starts 1,hbad,?_⟩)
    intro y hy
    obtain ⟨hb,ht⟩ := (Board.mem ..).mp hy
    rw [pow_zero]
    exact ⟨hb,ht,one_dvd _⟩
  exact hs.not_ge ((Stop.origin hw).ge.trans (Z.share_size 0))

theorem Alarm.two (h : Alarm w Z a (n+1)) (hs : 2*Z.size < 1) :
    (w.starts 2).card < 2*2^(a 1) := by
  have he := Z.split_two 0 0
  rw [Stop.part_zero,pow_zero,add_zero] at he
  have hu := (h.down 0).root (by linarith [(Z.part 1 1).size_nonneg])
  have hv := (h.down 1).root (by linarith [(Z.part 1 0).size_nonneg])
  rw [show (2:ℤ)=2*1 by decide,w.split]
  simp only [zero_add] at hu hv
  omega

theorem select (hs : 2*Z.size < 1) : ∃ r : ℤ, (0 ≤ r ∧ r < 2) ∧ 2*(Z.part 1 r).size < 1 := by
  have he := Z.split_two 0 0
  rw [Stop.part_zero,pow_zero,add_zero] at he
  by_cases h : 2*(Z.part 1 0).size < 1
  · exact ⟨0,by decide,h⟩
  exact ⟨1,by decide,by linarith⟩

end Erdos195.Sail

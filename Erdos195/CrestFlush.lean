import Erdos195.CrestPaint

/-! # A popular rainbow surviving both site and step deletions -/

namespace Erdos195.Crest
open Erdos195.Gale Erdos195.Squall Finset

variable {p : Ranking} {T X D U s n m r b k : ℕ} {E W : Finset ℕ} {paint : Tile → ℕ}

def Hand (p : Ranking) (X T D n : ℕ) (E W : Finset ℕ) (paint : Tile → ℕ) (m : ℕ) :=
  let R := pile p X T D (X/4) E
  let V := vetted R paint m
  (∃ S : Finset Tile, S.card=n+1 ∧ Pack S E (fun a =>
    Gale.Within p X T D (X/4) a ∧ a.2 ∉ W ∧ Hot R paint m a) ∧
    Set.InjOn Prod.snd (S : Set Tile)) ∧
  3*n*(128*n+1) ≤ #{a ∈ V | a.2 ∉ W}
/-- An adversary may delete vertices, forbid steps, and colour every
potential witness. Each chosen stride admits more than m independent
copies in the same colour, even after the vertex deletion. -/
def Flush (p : Ranking) (X T D U n : ℕ) :=
  ∀ (E W : Finset ℕ), E.card ≤ 256*n → W.card ≤ n →
    ∀ (paint : Tile → ℕ) (r m : ℕ), (∀ a, paint a < r) → U*r*m ≤ 128*n →
    Hand p X T D n E W paint m

theorem deal (h : Store (pile p X T D (X/4) E) D U (256*n))
    (hm : 4*n ≤ #(Strait.rough D U)) (hn : 0 < n) (hw : W.card ≤ n)
    (hc : ∀ a, paint a < r) (ht : U*r*m ≤ 128*n) :
    Hand p X T D n E W paint m := by
  have v := h.prune (fun i _ => hc i) (n := 128*n) (m := m) (by omega)
  constructor
  · obtain ⟨S,hs,c,q⟩ := v.rainbow (E := ∅) (W := W) (n := n) (by simp;omega) (by omega)
    have f (i) (hi : i ∈ S) := mem_vetted.mp (c.valid i hi).1
    exact ⟨S,hs,⟨fun i hi => ⟨(mem_pile.mp (f i hi).1).1,(c.valid i hi).2,(f i hi).2⟩,
      fun i hi => (mem_pile.mp (f i hi).1).2,c.separate⟩,q⟩
  have := losses D U W
  exact le_trans (Nat.mul_le_mul_right _ (by omega)) (v.volume W)

theorem Ready.flush (r : Ready k b) (h : Dip p T (2^k) (2^b))
    (hp : Function.Injective p) (h4 : Span.Protected p (↑(2^k:ℕ))) :
    Flush p (2^k) T (mesh k b) (2^scale b) (width k b) := by
  intro E W e w paint v m hc ht
  exact deal (r.store h hp h4 e) r.meshes (by unfold width;positivity) w hc ht

end Erdos195.Crest

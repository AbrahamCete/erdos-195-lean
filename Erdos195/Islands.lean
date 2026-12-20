import Erdos195.IslandRank

/-!
# Four-term progressions can be confined to arbitrarily separated islands

The same interval contains the four absolute values and the exact
2-adic valuation of the common difference. Its sign is fixed throughout
the island. There is no restriction on the requested gap function.
-/

namespace Erdos195

namespace Island.Chain

open Ray

variable {T : ℕ} {g : ℕ → ℕ} (c : Chain T g)

def left (i : ℕ) := cut T g (c.s i)-1

def right (i : ℕ) := top (c.s (i+1))

theorem start : T < c.left 0 := by unfold left cut top; omega

theorem gaps (i : ℕ) :
    c.left i ≤ c.right i ∧ c.right i + g (c.right i) < c.left (i+1) := by
  constructor
  · have := (c.step i).jump
    unfold left right top
    omega
  · unfold left right cut
    omega

theorem classify {a b : ℤ} (h₁ : c.rank a < c.rank b)
    (h₂ : c.rank b < c.rank (2*b-a)) (h₃ : c.rank (2*b-a) < c.rank (3*b-2*a)) :
    ∃ i, Bounds (c.left i) (c.right i) a b ∧
      ((i%2 = 0 ∧ 0 ≤ b ∧ 2*b-a < 0) ∨ (i%2 = 1 ∧ b < 0 ∧ 0 ≤ 2*b-a)) := by
  obtain ⟨i,hb,hf⟩ := c.first b
  have hm := c.mixed h₁ h₂ h₃
  have hn : ¬(c.actual (i+1)).Seen (2*b-a) := by
    intro he
    have hu := (c.step i).fresh ((c.succ_seen i b).mp hb)
      (fun hs => hf ((c.coord_seen _ _).mpr hs))
    have ht : ¬(c.actual i).Seen (2*b-a) := fun hx => hf (c.earlier h₂ hx).1
    have hw := (c.step i).fresh ((c.succ_seen i _).mp he)
      (fun hs => ht ((c.coord_seen _ _).mpr hs))
    unfold orient rev at hu hw
    split at hu <;> split at hw <;> omega
  obtain ⟨ha,hab⟩ := c.earlier h₁ hb
  rw [c.succ_coord,c.succ_coord] at hab
  rw [c.succ_seen] at ha hb hn
  rw [c.coord_seen] at hf
  have hp := (c.step i).fresh hb hf
  have hc : orient i (2*b-a) < 0 := by
    unfold orient rev at hp ⊢
    split at hp <;> split <;> omega
  have he : (c.actual (i+2)).Seen (2*b-a) := by
    apply (c.succ_seen (i+1) _).mpr
    rw [orient_succ]
    have hma := (c.s (i+1)).bound' _ ha
    rw [orient_third] at hc ⊢
    apply (c.step (i+1)).cover _ (by unfold rev; omega)
    unfold rev
    omega
  have hcd := c.ordered h₃ he
  rw [c.coord,c.coord,orient_succ,orient_succ,orient_succ,orient_succ,
      rev_rev,rev_rev,orient_third,orient_last] at hcd
  rw [orient_third] at hc hn
  have hs := seam (c.step i) (c.step (i+1)) hb hf hab hc hn hcd
  refine ⟨i,?_⟩
  by_cases hi : i%2 = 0
  · simp only [orient, ite_eq_left hi] at hs hp hc
    exact ⟨hs.widen,.inl ⟨hi,hp,hc⟩⟩
  · simp only [orient, ite_eq_right hi] at hs hp hc
    refine ⟨hs.reflect (by unfold top; omega),.inr ⟨by omega,?_⟩⟩
    unfold rev at hp hc
    omega

end Island.Chain

open Island in
/-- Each ordered four crosses the origin *between its two middle terms*.
The four magnitudes and the exact valuation of the step belong to one
finite interval. Successive intervals have an arbitrarily prescribed
gap, even as a function of the actual previous endpoint. -/
theorem separated_islands (T : ℕ) (g : ℕ → ℕ) :
    ∃ (f : ℕ ≃ ℤ) (L U : ℕ → ℕ), T < L 0 ∧
    (∀ i, L i ≤ U i ∧ U i + g (U i) < L (i+1)) ∧
    ∀ a b, f.symm a < f.symm b → f.symm b < f.symm (2*b-a) →
      f.symm (2*b-a) < f.symm (3*b-2*a) →
      ∃ i, Bounds (L i) (U i) a b ∧
        ((i%2 = 0 ∧ 0 ≤ b ∧ 2*b-a < 0) ∨ (i%2 = 1 ∧ b < 0 ∧ 0 ≤ 2*b-a)) := by
  obtain ⟨c⟩ := chain_exists T g
  obtain ⟨f,hf⟩ := enumerate_ranking _ c.inj
  have h (x y : ℤ) (hlt : f.symm x < f.symm y) : c.rank x < c.rank y := by
    simpa using hf hlt
  exact ⟨f,c.left,c.right,c.start,c.gaps,fun _ _ h₁ h₂ h₃ =>
    c.classify (h _ _ h₁) (h _ _ h₂) (h _ _ h₃)⟩

end Erdos195

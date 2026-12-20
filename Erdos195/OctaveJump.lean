import Erdos195.OctaveCertificate
import Erdos195.HingeCentered

/-!
# Large exact interval transitions

On a line, an endpoint either advances at most one unit or advances
by more than 7/2 of the old length. Combining both ends rules out
eightfold or smaller increases in large concentric cuts.
-/

namespace Erdos195.Hinge

theorem Octave.probe {w : ℕ → ℤ}
    (hi : ∀ i j, i < 267 → j < 267 → w i = w j → i = j)
    (hb : ∀ i j, j < 267 → First 18 59 i j → w i < w j) :
    ∃ i j k l, Probe i j k l ∧ w i < w j ∧ w j < w k ∧ w k < w l := by
  by_contra! h
  exact impossible ⟨w,hi,hb, fun i j k l hp x y z => (not_lt.mpr (h i j k l hp x y)) z⟩

theorem Octave.forbidden : ¬ Fits 18 59 190 := by
  rintro ⟨f⟩
  obtain ⟨i,j,k,l,h,ha,hb,hc⟩ := probe f.inj f.block
  exact f.free i j k l h.1 h.2.1 h.2.2.2.1 h.2.2.2.2.1 ha hb hc

variable {p : Ranking} {m n : ℕ} {a A b B g L : ℤ}

theorem long_jump (hi : Function.Injective p) (hf : FourFree p)
    (hL : 2048 ≤ L) (hg : 2 ≤ g) (ht : ∀ z, -L ≤ z → Match p m n g z) :
    7*L < 2*g := by
  have := jump hi hf (by omega : 1024 ≤ L) hg ht
  by_contra hh
  let d := g/60+1
  let s := max (18*d-L) (max 0 (g-59*d))
  have hs : Sample 18 59 L g d s := by
    norm_num [Sample]
    omega
  obtain ⟨z,hz,_,he⟩ := charge (m := m) (n := n) hi hf Octave.forbidden hs
  exact he (ht z hz)

theorem any_interval (hi : Function.Injective p) (hf : FourFree p)
    (hm : Approx p m a A ∅) (hn : Approx p n b B ∅) (ho : m ≤ n)
    (hw : 2048 ≤ A-a) :
    (a-b ≤ 1 ∨ 7*(A-a) < 2*(a-b)) ∧ (B-A ≤ 1 ∨ 7*(A-a) < 2*(B-A)) := by
  obtain ⟨hu,hv⟩ := approximate_nesting hm hn ho (by simp; omega)
  simp at hu hv
  constructor
  · refine or_iff_not_imp_left.mpr fun h => ?_
    apply long_jump (m := m) (n := n) (affine_inj hi (a-1) (show (-1:ℤ) ≠ 0 by decide))
      (affine_fourFree hf _ _) hw (by omega)
    intro z hz
    have h₁ := hm (a-1+(-1)*z) (by simp)
    have h₂ := hn (a-1+(-1)*z) (by simp)
    unfold Match
    dsimp
    omega
  · refine or_iff_not_imp_left.mpr fun h => ?_
    apply long_jump (m := m) (n := n) (affine_inj hi A (show (1:ℤ) ≠ 0 by decide))
      (affine_fourFree hf _ _) hw (by omega)
    intro z hz
    have h₁ := hm (A+1*z) (by simp)
    have h₂ := hn (A+1*z) (by simp)
    unfold Match
    dsimp
    omega

end Erdos195.Hinge

namespace Erdos195.CutBand

theorem eightfold {p : Ranking} {r s : ℤ} {m n : ℕ}
    (hi : Function.Injective p) (hf : FourFree p) (hr : At p m r) (hs : At p n s)
    (h₀ : 1024 ≤ r) (hrs : r < s) : 8*r < s := by
  have h := sevenfold hi hf hr hs (by omega) hrs
  have hmn : m ≤ n := by
    have := hr r
    have := hs r
    omega
  have hu : Hinge.Approx p m (-r) r ∅ := fun x _ => hr x
  have hv : Hinge.Approx p n (-s) s ∅ := fun x _ => hs x
  have := Hinge.any_interval hi hf hu hv hmn (by omega)
  omega

end Erdos195.CutBand

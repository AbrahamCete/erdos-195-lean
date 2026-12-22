import Erdos195.SpanBoard
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Counting low words in an arbitrary set of lane numbers -/

namespace Erdos195.Rill

def Cover (A : ℤ → Prop) (n k : ℕ) : Prop :=
  ∃ S : Finset ℤ, S.card ≤ k ∧ ∀ x, A x → x%2^n ∈ S

def child (A : ℤ → Prop) (r : ℤ) := fun x => A (2*x+r)
def Bit (j : ℤ) := j = 0 ∨ j = 1

variable {A B : ℤ → Prop} {n k t l : ℕ} {j : ℤ}

theorem Cover.zero (A : ℤ → Prop) : Cover A 0 1 :=
  ⟨{0},by simp,fun x _ => by simp⟩

theorem Cover.empty (ha : ∀ x, ¬A x) (n : ℕ) : Cover A n 0 :=
  ⟨∅,by simp,fun x h => (ha x h).elim⟩

theorem Cover.mono (h : Cover A n k) (hle : k ≤ l) : Cover A n l := by
  obtain ⟨s,hs,hh⟩ := h
  exact ⟨s,hs.trans hle,hh⟩

theorem Cover.map (h : Cover A n k) (f : ℤ → ℤ)
    (hf : ∀ a b, a ≡ b [ZMOD 2^n] → f a ≡ f b [ZMOD 2^n])
    (hab : ∀ x, B x → ∃ y, A y ∧ x = f y) : Cover B n k := by
  obtain ⟨s,hs,hh⟩ := h
  refine ⟨s.image (fun z => f z % 2^n),Finset.card_image_le.trans hs,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := hab x hx
  exact Finset.mem_image.mpr ⟨_,hh y hy,hf _ _ (Int.emod_emod _ _)⟩

private theorem affix (x r : ℤ) (n : ℕ) :
    (2*(x%2^n)+r)%2^(n+1) = (2*x+r)%2^(n+1) := by
  rw [pow_succ']
  exact (Int.ModEq.mul_left' (show x%2^n ≡ x [ZMOD 2^n] from Int.emod_emod _ _)).add
    (Int.ModEq.refl _)

theorem Cover.split (hj : Bit j) (ha : Cover (child A j) n k)
    (hb : Cover (child A (1-j)) n l) : Cover A (n+1) (k+l) := by
  obtain ⟨s,hs,h⟩ := ha
  obtain ⟨u,hu,g⟩ := hb
  let f (b z : ℤ) := (2*z+b)%2^(n+1)
  refine ⟨s.image (f j) ∪ u.image (f (1-j)),Finset.card_union_le _ _ |>.trans
    (Nat.add_le_add (Finset.card_image_le.trans hs) (Finset.card_image_le.trans hu)),?_⟩
  intro x hx
  apply Finset.mem_union.mpr
  have side (b : ℤ) (he : x=2*(x/2)+b) : child A b (x/2) ∧ f b (x/2%2^n)=x%2^(n+1) :=
    ⟨by unfold child; rwa [←he], by unfold f;rw [affix,←he]⟩
  unfold Bit at hj
  by_cases he : x%2=j
  · have := side j (by omega)
    exact .inl (Finset.mem_image.mpr ⟨_,h _ this.1,this.2⟩)
  have := side (1-j) (by omega)
  exact .inr (Finset.mem_image.mpr ⟨_,g _ this.1,this.2⟩)

theorem Cover.blocks (h : Cover A n k)
    (hh : ∀ r : ℤ, 0 ≤ r → r < 2^n → Cover (fun x => A (r+2^n*x)) t l) :
    Cover A (n+t) (k*l) := by
  classical
  obtain ⟨s,hs,h⟩ := h
  have aux (r : ℤ) : Cover (fun x => A (r%2^n+2^n*x)) t l :=
    hh _ (Int.emod_nonneg _ (by positivity)) (Int.emod_lt_of_pos _ (by positivity))
  choose u hu hmem using aux
  let f (r z : ℤ) := (r%2^n+2^n*z)%2^(n+t)
  refine ⟨s.biUnion (fun r => (u r).image (f r)),?_,?_⟩
  · exact Finset.card_biUnion_le.trans
      ((Finset.sum_le_card_nsmul _ _ l (fun r _ => Finset.card_image_le.trans (hu r))).trans
        (by simpa using Nat.mul_le_mul_right l hs))
  intro x hx
  let r := x%2^n
  let y := x/2^n
  have he : r%2^n+2^n*y=x := by
    unfold r y; rw [Int.emod_emod];exact Int.emod_add_mul_ediv _ _
  have hev : f r (y%2^t)=x%2^(n+t) := by
    unfold f
    rw [pow_add]
    exact ((Int.ModEq.refl (r%2^n)).add
      (Int.ModEq.mul_left' (show y%2^t ≡ y [ZMOD 2^t] from Int.emod_emod _ _))).trans
        (he ▸ Int.ModEq.refl _)
  exact Finset.mem_biUnion.mpr ⟨_,h _ hx,
    Finset.mem_image.mpr ⟨_,hmem r y (by dsimp only; rwa [he]),hev⟩⟩

theorem Cover.count {S : Finset ℤ} (h : Cover A n k)
    (hs : ∀ x ∈ S, A x ∧ 0 ≤ x ∧ x < 2^n) : S.card ≤ k := by
  obtain ⟨u,hu,h⟩ := h
  refine (Finset.card_le_card ?_).trans hu
  intro x hx
  obtain ⟨ha,hx,hb⟩ := hs x hx
  simpa only [Int.emod_eq_of_lt hx hb] using h x ha

end Erdos195.Rill

import Erdos195.StackLate

/-!
# A single direction and both centre parities survive arbitrary vertex deletion
-/

namespace Erdos195.Stack

open Beacon Finset

def Clear (E : Finset ℤ) (x y : ℤ) := x ∉ E ∧ y ∉ E ∧ 2*y-x ∉ E

def Guard (p : Ranking) (E : Finset ℤ) (i j : ℤ) := ∀ x y, Arm p x y → Clear E x y →
  (x < y → y%2=i) ∧ (y < x → y%2=j)

def Weak (K : ℕ) (p : Ranking) := ∃ i j : ℤ, ∃ E : Finset ℤ, E.card ≤ K ∧
  (0 ≤ i ∧ i < 2) ∧ (0 ≤ j ∧ j < 2) ∧ Guard p E i j

variable {K : ℕ} {p : Ranking} {x y i j : ℤ} {E : Finset ℤ}

theorem Guard.late (g : Guard p E i j) : Late p (E.sup p+1) i j := by
  intro a b ht he
  have clear (u : ℤ) (hu : p a ≤ p u) : u ∉ E := by
    intro hm
    have := Finset.le_sup (f := p) hm
    omega
  exact g _ _ he ⟨clear _ le_rfl,clear _ he.2.1.le,clear _ (he.2.1.trans he.2.2).le⟩

theorem Weak.late (h : Weak K p) : LateBits p := by
  obtain ⟨i,j,E,_,hi,hj,g⟩ := h
  exact ⟨i,j,E.sup p+1,hi,hj,g.late⟩

theorem Guard.safe (g : Guard p E i j) (hp : Function.Injective p)
    (he : i ≠ j) (hx : x%2=i) (hy : y%2 ≠ i) (lt : x < y)
    (cx : Clear E x y) (cy : Clear E y x) : Safe p x y := by
  constructor
  · intro hm
    rcases lt_or_gt_of_ne (hp.ne (show 2*y-x ≠ y by omega)) with ht|ht
    · exact ht
    · exact False.elim (hy ((g x y ⟨by omega,hm,ht⟩ cx).1 lt))
  · intro hm
    rcases lt_or_gt_of_ne (hp.ne (show 2*x-y ≠ x by omega)) with ht|ht
    · exact ht
    · have := (g y x ⟨by omega,hm,ht⟩ cy).2 lt
      omega

private theorem avoid (he : E.card ≤ K) {A B : Finset ℤ}
    (ha : 3*K+1 ≤ A.card) (hb : 3*K+1 ≤ B.card) :
    ∃ a ∈ A, ∃ b ∈ B, Clear E a b ∧ Clear E b a := by
  obtain ⟨a,ma,na⟩ := exists_mem_notMem_of_card_lt_card (show E.card < A.card by omega)
  let F := E.image (fun z => 2*a-z)
  let G := E.image (fun z => (z+a)/2)
  have f : F.card ≤ K := card_image_le.trans he
  have g : G.card ≤ K := card_image_le.trans he
  have sz : (E ∪ F ∪ G).card < B.card :=
    lt_of_le_of_lt (card_union_le _ _) (by have := card_union_le E F; omega)
  obtain ⟨b,mb,nb⟩ := exists_mem_notMem_of_card_lt_card sz
  simp only [mem_union,not_or] at nb
  exact ⟨a,ma,b,mb,⟨na,nb.1.1,fun h => nb.2 (mem_image.mpr ⟨_,h,by omega⟩)⟩,
    ⟨nb.1.1,na,fun h => nb.1.2 (mem_image.mpr ⟨_,h,by omega⟩)⟩⟩

theorem no_weak (hp : Function.Injective p) : ¬AtNodes (Weak K) p := by
  intro h
  apply no_quiet (K := 3*K+1) hp (V := 1) (R := 64) le_rfl le_rfl
  intro k r
  let q := zoom p k r
  have nodes : AtNodes LateBits q := by
    intro s a
    rw [show zoom q s a = zoom p (k+s) (2^k*a+r) by
      funext x; unfold q zoom; congr 1; ring]
    exact (h _ _).late
  obtain ⟨i,j,E,he,hi,_,g⟩ := h k r
  have inj := zoom_inj hp k r
  have ne : i ≠ j := fun e => no_same inj nodes hi (e.symm ▸ g.late)
  refine ⟨i,hi,?_⟩
  rintro ⟨A,B,ha,hb,t⟩
  obtain ⟨x,hx,y,hy,ca,cb⟩ := avoid he ha hb
  obtain ⟨mx,my,far,bad⟩ := t x hx y hy
  apply bad (g.safe inj ne mx my _ ca cb)
  apply lt_of_mul_lt_mul_left _ (show (0:ℤ) ≤ 2^k by positivity)
  dsimp only at far
  rcases far with ⟨_,_⟩|⟨_,_⟩ <;> omega

/-- All surviving triples have a common spatial direction; each requested bit
can be enforced even with a different set of deleted vertices. -/
def Tough (p : Ranking) (K : ℕ) (P : ℤ → ℤ → Prop) := ∀ i : ℤ, 0 ≤ i → i < 2 →
  ∀ E : Finset ℤ, E.card ≤ K → ∃ x y : ℤ, Arm p x y ∧ P x y ∧ y%2=i ∧ Clear E x y

theorem mixed (hp : Function.Injective p) (K : ℕ) :
    ∃ (k : ℕ) (r : ℤ), Tough (zoom p k r) K (· < ·) ∨ Tough (zoom p k r) K (· > ·) := by
  by_contra! h
  apply no_weak (K := 2*K) hp
  intro k r
  obtain ⟨a,b⟩ := h k r
  unfold Tough at a b
  push Not at a b
  obtain ⟨i,hi,hi',E,he,g⟩ := a
  obtain ⟨j,hj,hj',F,hf,t⟩ := b
  have hx : (E ∪ F).card ≤ 2*K := (card_union_le _ _).trans (by omega)
  refine ⟨1-i,1-j,E ∪ F,hx,⟨by omega,by omega⟩,⟨by omega,by omega⟩,?_⟩
  intro x y he' hc
  simp only [Clear,mem_union,not_or] at hc
  constructor
  · intro lt
    by_contra hn
    exact g x y he' lt (by omega) ⟨hc.1.1,hc.2.1.1,hc.2.2.1⟩
  · intro lt
    by_contra hn
    exact t x y he' lt (by omega) ⟨hc.1.2,hc.2.1.2,hc.2.2.2⟩

end Erdos195.Stack

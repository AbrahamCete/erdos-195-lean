import Erdos195.RunRare

/-!
# Small deficits under reflection

The comparison set W is free. We test how many of its earlier points
do not have their mirror in the same earlier set. All arithmetic is
on ℤ; no parity or sign convention is part of the counting lemmas.
-/

open Finset

namespace Erdos195.Mirror

open Runs

def earlier (p : Ranking) (W : Finset ℤ) (b : ℤ) : Finset ℤ :=
  W.filter fun x => p x < p b

def loss (E : Finset ℤ) (b : ℤ) : Finset ℤ :=
  E.filter fun x => 2*b-x ∉ E

variable {E F W : Finset ℤ} {b c x : ℤ} {p : Ranking} {m : ℕ}

theorem mem_earlier : x ∈ earlier p W b ↔ x ∈ W ∧ p x < p b := mem_filter
theorem mem_loss : x ∈ loss E b ↔ x ∈ E ∧ 2*b-x ∉ E := mem_filter

/-- Two almost-symmetries compose into a translation with a controlled
number of holes. No order is needed in this lemma. -/
theorem debt (h : E ⊆ F) (b c : ℤ) :
    #(rim E (2*c-2*b)) ≤ #(loss E b)+#(loss F c)+#(F \ E) := by
  let A := (loss F c).image (fun x => 2*b-x)
  let B := (F \ E).image (fun x => x-(2*c-2*b))
  have sub : rim E (2*c-2*b) ⊆ loss E b ∪ A ∪ B := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_rim.mp hx
    by_cases h1 : 2*b-x ∈ E
    · by_cases h2 : 2*c-(2*b-x) ∈ F
      · exact mem_union_right _ (mem_image.mpr
          ⟨x+(2*c-2*b),mem_sdiff.mpr ⟨by rwa [show x+(2*c-2*b) = 2*c-(2*b-x) by omega],hx'⟩,
            by omega⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
          ⟨2*b-x,mem_loss.mpr ⟨h h1,h2⟩,by omega⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_loss.mpr ⟨hx,h1⟩))
  have h1 := (card_le_card sub).trans (card_union_le _ _)
  have h2 := card_union_le (loss E b) A
  have h3 : #A ≤ #(loss F c) := card_image_le
  have h4 : #B ≤ #(F \ E) := card_image_le
  omega

theorem short (hp : Function.Injective p) (h : p b < p c) (hg : p c ≤ p b+m)
    (hb : #(loss (earlier p W b) b) ≤ m) (hc : #(loss (earlier p W c) c) ≤ m) :
    #(rim (earlier p W b) (2*c-2*b)) ≤ 3*m := by
  have sub : earlier p W b ⊆ earlier p W c := by
    intro x hx
    obtain ⟨hw,ht⟩ := mem_earlier.mp hx
    exact mem_earlier.mpr ⟨hw,ht.trans h⟩
  have hh : #(earlier p W c \ earlier p W b) ≤ #(Ico (p b) (p c)) := by
    apply card_le_card_of_injOn p _ hp.injOn
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    obtain ⟨hx1,hx2⟩ := mem_earlier.mp hx
    exact mem_Ico.mpr ⟨le_of_not_gt (fun hl => hx' (mem_earlier.mpr ⟨hx1,hl⟩)),hx2⟩
  rw [Nat.card_Ico] at hh
  have := debt sub b c
  omega

/-- Use a numeric extremum of the points that do have mirrors. The
two ends of this surviving set sum to the doubled centre. -/
def bottom (E : Finset ℤ) (m : ℕ) :=
  E.filter fun x => #(E.filter fun y => y < x) ≤ m

def top (E : Finset ℤ) (m : ℕ) :=
  E.filter fun x => #(E.filter fun y => x < y) ≤ m

theorem bottom_card (E : Finset ℤ) (m : ℕ) : #(bottom E m) ≤ m+1 := by
  rcases (bottom E m).eq_empty_or_nonempty with h0 | he
  · simp [h0]
  let b := (bottom E m).max' he
  have hb : b ∈ bottom E m := max'_mem _ _
  have sub : (bottom E m).erase b ⊆ E.filter (fun y => y < b) := by
    intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_le_of_ne (le_max' _ _ hx) hne⟩
  have := (card_le_card sub).trans (mem_filter.mp hb).2
  rw [card_erase_of_mem hb] at this
  omega

theorem top_card (E : Finset ℤ) (m : ℕ) : #(top E m) ≤ m+1 := by
  rcases (top E m).eq_empty_or_nonempty with h0 | he
  · simp [h0]
  let b := (top E m).min' he
  have hb : b ∈ top E m := min'_mem _ _
  have sub : (top E m).erase b ⊆ E.filter (fun y => b < y) := by
    intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_le_of_ne (min'_le _ _ hx) hne.symm⟩
  have := (card_le_card sub).trans (mem_filter.mp hb).2
  rw [card_erase_of_mem hb] at this
  omega

theorem ends (he : m < #E) (hl : #(loss E b) ≤ m) :
    ∃ x ∈ bottom E m, ∃ y ∈ top E m, 2*b = x+y := by
  let G := E \ loss E b
  have hG : G.Nonempty := by
    apply card_pos.mp
    unfold G
    rw [card_sdiff_of_subset (show loss E b ⊆ E from filter_subset _ _)]
    omega
  let x := G.min' hG
  have hx : x ∈ G := min'_mem _ _
  obtain ⟨hx1,hx2⟩ := mem_sdiff.mp hx
  have hy : 2*b-x ∈ E := of_not_not fun h => hx2 (mem_loss.mpr ⟨hx1,h⟩)
  have low : (E.filter fun z => z < x) ⊆ loss E b := by
    intro z hz
    obtain ⟨hz,hzx⟩ := mem_filter.mp hz
    by_contra hn
    exact hzx.not_ge (min'_le _ _ (show z ∈ G from mem_sdiff.mpr ⟨hz,hn⟩))
  have high : (E.filter fun z => 2*b-x < z) ⊆ loss E b := by
    intro z hz
    obtain ⟨hz,hzx⟩ := mem_filter.mp hz
    apply mem_loss.mpr
    refine ⟨hz,?_⟩
    intro he'
    have h' : 2*b-z ∈ G := mem_sdiff.mpr ⟨he', fun h =>
      (mem_loss.mp h).2 (by simpa using hz)⟩
    have hh : x ≤ 2*b-z := min'_le _ _ h'
    omega
  exact ⟨x,mem_filter.mpr ⟨hx1,(card_le_card low).trans hl⟩,2*b-x,
    mem_filter.mpr ⟨hy,(card_le_card high).trans hl⟩,by omega⟩

theorem multiplicity {B : Finset ℤ} (he : m < #E)
    (hl : ∀ b ∈ B, #(loss E b) ≤ m) : #B ≤ (m+1)^2 := by
  let pairs := bottom E m ×ˢ top E m
  have hh : B ⊆ pairs.image (fun z => (z.1+z.2)/2) := by
    intro b hb
    obtain ⟨x,hx,y,hy,hs⟩ := ends he (hl _ hb)
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,
      show (x+y)/2 = b by omega⟩
  have h := (card_le_card hh).trans card_image_le
  unfold pairs at h
  rw [card_product] at h
  rw [sq]
  exact h.trans (Nat.mul_le_mul (bottom_card E m) (top_card E m))

end Erdos195.Mirror

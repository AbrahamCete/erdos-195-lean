import Erdos195.StripCount

/-!
# Charging escaped points in a chronological part of a finite sample

Whenever a source precedes a centre, an escaped reflection is one
of that centre's deficits. Sources and centres need not be consecutive.
-/

open Finset

namespace Erdos195.Strip

open Mirror

def weight (p : Ranking) (W Y : Finset ℤ) :=
  ∑ b ∈ Y, #(loss (earlier p W b) b)

/-- X is the older part, and Y the whole remaining part of the sample. -/
def Before (p : Ranking) (X Y : Finset ℤ) :=
  ∀ x ∈ X, ∀ b ∈ Y, p x < p b

variable {p : Ranking} {A H T X Y W R : Finset ℤ} {q : ℕ}

theorem Before.separate (h : Before p X Y) : Disjoint X Y := by
  apply disjoint_left.mpr
  intro x hx hy
  exact (h x hx x hy).false

theorem Before.sub (h : Before p X Y) (ha : A ⊆ X) (hh : H ⊆ Y) :
    Before p A H := fun x hx b hb => h x (ha hx) b (hh hb)

theorem weight_mono (p : Ranking) (W : Finset ℤ) (sub : H ⊆ Y) :
    weight p W H ≤ weight p W Y :=
  sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

theorem price (ha : A ⊆ W) (he : Before p A H)
    (ht : ∀ a ∈ A, ∀ b ∈ H, 2*b-a ∈ W → 2*b-a ∈ T) :
    #(table A H T) ≤ weight p W H := by
  let F (b : ℤ) := (loss (earlier p W b) b).image fun a => (a,b)
  have sub : table A H T ⊆ H.biUnion F := by
    rintro ⟨a,b⟩ h
    obtain ⟨h1,h2,h3⟩ := mem_table.mp h
    have hh : a ∈ loss (earlier p W b) b := mem_loss.mpr
      ⟨mem_earlier.mpr ⟨ha h1,he a h1 b h2⟩,fun h => h3 (ht a h1 b h2 (mem_earlier.mp h).1)⟩
    exact mem_biUnion.mpr ⟨b,h2,mem_image.mpr ⟨a,hh,rfl⟩⟩
  exact ((card_le_card sub).trans card_biUnion_le).trans
    (sum_le_sum (fun _ _ => card_image_le))

/-- If the centres outnumber new admissible targets by two strips,
a square's worth of source-centre pairs escape. -/
theorem square (ha : A ⊆ W) (he : Before p A H) (hy : H ⊆ Y)
    (ht : ∀ a ∈ A, ∀ b ∈ H, 2*b-a ∈ W → 2*b-a ∈ T)
    (hs : q ≤ #A) (hh : #T+2*q ≤ #A+#H) (hq : q ≤ #H) :
    q^2 ≤ weight p W Y := by
  have hl := layers hs hq T
  have hb : q^2 ≤ #(table A H T) := by
    nlinarith only [hl,Nat.mul_le_mul_left q hh]
  exact hb.trans ((price ha he ht).trans (weight_mono _ _ hy))

/-- Robust to deleting q arbitrary centres from the count. -/
theorem robust (ha : A ⊆ W) (he : Before p A H) (hy : H ⊆ Y)
    (ht : ∀ a ∈ A, ∀ b ∈ H, 2*b-a ∈ W → 2*b-a ∈ T)
    (hs : q ≤ #A) (hh : #T+3*q ≤ #A+#H) (hq : 2*q ≤ #H)
    (hr : #R ≤ q) :
    q^2 ≤ weight p W (Y \ R) := by
  have hc := card_le_card_sdiff_add_card (s := H) (t := R)
  have sub : H \ R ⊆ Y \ R := fun _ hz =>
    mem_sdiff.mpr ⟨hy (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
  exact square ha (he.sub Subset.rfl sdiff_subset) sub
    (fun a h b hb => ht a h b (mem_sdiff.mp hb).1) hs (by omega) (by omega)

end Erdos195.Strip

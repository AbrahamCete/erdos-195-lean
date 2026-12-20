import Erdos195.MirrorBudget

/-! # A sharp alternative when the sample of earlier points is small -/

open Finset

namespace Erdos195.Mirror

variable {p : Ranking} {B W : Finset ℤ} {N m : ℕ}

/-- If there are at most m older reference points, retaining even one
reflected pair specifies the centre as a midpoint in a fixed m-point set. -/
theorem small (he : ∀ b ∈ B, #(earlier p W b) ≤ m)
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) < #(earlier p W b)) :
    #B ≤ m^2 := by
  rcases B.eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  obtain ⟨c,hc,hmax⟩ := exists_max_image B p h0
  let E := earlier p W c
  have sub : B ⊆ (E ×ˢ E).image (fun z => (z.1+z.2)/2) := by
    intro b hb
    let F := earlier p W b
    have hF : F ⊆ E := by
      intro x hx
      obtain ⟨hx1,hx2⟩ := mem_earlier.mp hx
      exact mem_earlier.mpr ⟨hx1,hx2.trans_le (hmax _ hb)⟩
    have h' : ∃ x ∈ F, 2*b-x ∈ F := by
      by_contra! h
      have hh : F ⊆ loss F b := fun x hx => mem_loss.mpr ⟨hx,h x hx⟩
      exact (hl b hb).not_ge (card_le_card hh)
    obtain ⟨x,hx,hy⟩ := h'
    exact mem_image.mpr ⟨(x,2*b-x),mem_product.mpr ⟨hF hx,hF hy⟩,
      show (x+(2*b-x))/2 = b by omega⟩
  have hh := (card_le_card sub).trans card_image_le
  rw [card_product] at hh
  rw [sq]
  exact hh.trans (Nat.mul_le_mul (he c hc) (he c hc))

/-- Uniform in W, with no density or timing hypothesis on W. Outside
the stated exception either all earlier reference points lack a mirror,
or more than m do. -/
theorem all_or_many (hp : Function.Injective p) (h4 : FourFree p)
    (ht : ∀ b ∈ B, p b < N) (cap : #W ≤ N)
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m)
    (hr : ∀ b ∈ B, #(loss (earlier p W b) b) < #(earlier p W b))
    (hm : 6 ≤ m) (hn : 3^(150*m) ≤ N) :
    m*#B ≤ 4*N := by
  let A := B.filter (fun b => #(earlier p W b) ≤ m)
  have sub : A ⊆ B := filter_subset _ _
  have h1 : #A ≤ m^2 := small (p := p) (W := W)
    (fun _ hw => (mem_filter.mp hw).2) (fun _ hw => hr _ (sub hw))
  have h2 : m*#(B \ A) ≤ 3*N := by
    refine few hp h4 (fun _ hw => ht _ (mem_sdiff.mp hw).1) cap ?_
      (fun _ hw => hl _ (mem_sdiff.mp hw).1) hm hn
    intro b hb
    obtain ⟨h,h'⟩ := mem_sdiff.mp hb
    exact lt_of_not_ge fun he => h' (mem_filter.mpr ⟨h,he⟩)
  have h3 : m*#A ≤ N := by
    calc
      _ ≤ m*m^2 := Nat.mul_le_mul_left _ h1
      _ = m^3 := by ring
      _ ≤ (3^m)^3 := Nat.pow_le_pow_left (Nat.lt_pow_self (by decide)).le _
      _ ≤ 3^(150*m) := by rw [← pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ N := hn
  rw [← card_sdiff_add_card_eq_card sub, mul_add]
  omega

end Erdos195.Mirror

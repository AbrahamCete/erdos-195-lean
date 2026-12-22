import Erdos195.WharfPack

/-! # Price of one more disjoint column -/

namespace Erdos195.Wharf
open Finset Erdos195.RayMerge

variable {A B : Ray} {s t X Y U V H : Finset ℕ} {R : ℕ → ℕ → Prop}
    {r k n m l x y : ℕ} {b : Bool}

variable {I : ℕ → Finset ℕ} {J : Finset ℕ} {f : ℕ → ℕ} {j q : ℕ}

def fee (q r m : ℕ) := m*(1+2*(q*(r+1))^2)

theorem vacancy (u : ∀ i ∈ J, #(I i) ≤ q) (w : #(I j) ≤ q)
    (a : fee q r (#J+1) ≤ #Y) (f : ℕ → ℕ) :
    ∃ y ∈ Y, Vacancy I r J f j y := by
  have c : #(slots (I j) r) ≤ q*(r+1) := by
    rw [slots_card];exact Nat.mul_le_mul_right _ w
  obtain ⟨L,hL,gL⟩ := margin false c (used_card u r f false) Y
  obtain ⟨D,hD,gD⟩ := margin true c (used_card u r f true) Y
  have b : #(J.image f ∪ (L ∪ D)) < #Y := by
    have d := (card_union_le (J.image f) (L ∪ D)).trans
      (Nat.add_le_add (card_image_le (s:=J)) ((card_union_le L D).trans (Nat.add_le_add hL hD)))
    exact lt_of_le_of_lt d (lt_of_lt_of_le (by unfold fee; ring_nf;omega) a)
  obtain ⟨y,h,e⟩ := exists_mem_notMem_of_card_lt_card b
  simp only [mem_union,not_or] at e
  exact ⟨y,h,e.1,by rintro (_|_);exact gL y h e.2.1;exact gD y h e.2.2⟩

theorem Board.extend (w : Board A B R s t U V H r k n l X Y b)
    (e : I j ⊆ X) (u : ∀ i ∈ J, #(I i) ≤ q) (v : #(I j) ≤ q)
    (a : q*l+fee q r (#J+1) ≤ n) (f : ℕ → ℕ) :
    ∃ y ∈ Y, Vacancy I r J f j y ∧
      ∀ x ∈ I j, Event A B R s t U V H r b x y := by
  obtain ⟨D,h,g,d⟩ := w.crop e
  have := Nat.mul_le_mul_right l v
  obtain ⟨y,t,c⟩ := vacancy u v (show fee q r (#J+1) ≤ #D by omega) f
  exact ⟨y,h t,c,fun x z => d x z y t⟩

end Erdos195.Wharf

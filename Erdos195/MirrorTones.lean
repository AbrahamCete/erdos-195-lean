import Erdos195.MirrorPalette

/-!
# The cost of the doubled centre residues

Use 2b modulo d as the label of a centre b. There is no need to divide
by two, even at a dyadic modulus. For any one label, almost all of the
seed has a reflected copy in W. Each point of W can witness at most one
label per occupied seed residue.
-/

open Finset

namespace Erdos195.Mirror

theorem double_count {α β : Type} {S : Finset α} {T : Finset β} {L U : ℕ}
    (R : α → β → Prop) [∀ x y, Decidable (R x y)]
    (lo : ∀ x ∈ S, L ≤ #(T.filter (R x)))
    (hi : ∀ y ∈ T, #(S.filter fun x => R x y) ≤ U) :
    #S*L ≤ #T*U := by
  calc
    _ = ∑ _ ∈ S, L := by simp
    _ ≤ ∑ x ∈ S, #(T.filter (R x)) := sum_le_sum lo
    _ = ∑ y ∈ T, #(S.filter fun x => R x y) := by
      simpa only [sum_boole,Nat.cast_id] using
        (sum_comm (s := S) (t := T) (f := fun x y => if R x y then (1:ℕ) else 0))
    _ ≤ ∑ _ ∈ T, U := sum_le_sum hi
    _ = _ := by simp

variable {p : Ranking} {B W E : Finset ℤ} {d r b x : ℤ} {m : ℕ}

theorem reflected (h : (2*b)%d = r) (x : ℤ) :
    (r-(2*b-x))%d = x%d := by
  rw [← h,Int.sub_emod,Int.emod_emod,← Int.sub_emod]
  congr 1
  omega

theorem from_tone (h : (2*b)%d = r) (x : ℤ) :
    (2*b-x)%d = (r-x)%d := by
  rw [← h,Int.sub_emod ((2*b)%d) x d,Int.emod_emod,← Int.sub_emod]

private theorem wall (he : ∀ b ∈ B, E ⊆ earlier p W b)
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m) (d : ℤ) :
    #(tones B d)*(#E-m) ≤ #W*#(palette E d) := by
  let R (r y : ℤ) := (r-y)%d ∈ palette E d
  have : ∀ r y, Decidable (R r y) := fun r y => by unfold R;infer_instance
  apply double_count R
  · intro r hr
    obtain ⟨b,hb,hb'⟩ := mem_image.mp hr
    let L := loss (earlier p W b) b
    have hc : #(E \ L) + #L ≥ #E := by
      have sub : E ⊆ (E \ L) ∪ L := by
        intro a ha
        by_cases h : a ∈ L
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩)
      exact (card_le_card sub).trans (card_union_le _ _)
    have hh : #E-m ≤ #(E \ L) := by
      have : #L ≤ m := hl _ hb
      omega
    refine le_trans hh ?_
    apply card_le_card_of_injOn (fun a => 2*b-a)
    · intro a ha
      obtain ⟨ha,ha'⟩ := mem_sdiff.mp ha
      have hg : 2*b-a ∈ earlier p W b := of_not_not fun h =>
        ha' (mem_loss.mpr ⟨he b hb ha,h⟩)
      refine mem_filter.mpr ⟨(mem_earlier.mp hg).1,?_⟩
      change (r-(2*b-a))%d ∈ palette E d
      rw [reflected hb']
      exact mem_image_of_mem _ ha
    · intro a _ c _ hh
      change 2*b-a = 2*b-c at hh
      omega
  · intro y _
    apply card_le_card_of_injOn (fun r => (r-y)%d)
    · exact fun _ h => (mem_filter.mp h).2
    · intro r hr s hs hh
      obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_filter.mp hr).1
      obtain ⟨b,_,rfl⟩ := mem_image.mp (mem_filter.mp hs).1
      change ((2*a)%d-y)%d = ((2*b)%d-y)%d at hh
      rw [← from_tone (b := a) rfl,← from_tone (b := b) rfl] at hh
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at hh ⊢
      rwa [show 2*a-y-(2*b-y) = 2*a-2*b by omega] at hh

theorem tone_bound (hm : 0 < m) (hs : 8*m ≤ #E) (hw : #W ≤ 9*#E)
    (he : ∀ b ∈ B, E ⊆ earlier p W b)
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m) (d : ℤ) :
    #(tones B d) ≤ 11*#(palette E d) := by
  have ha := wall he hl d
  have hh : #W ≤ 11*(#E-m) := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < #E-m by omega)
  exact ha.trans (by convert Nat.mul_le_mul_right (#(palette E d)) hh using 1;ring)

end Erdos195.Mirror

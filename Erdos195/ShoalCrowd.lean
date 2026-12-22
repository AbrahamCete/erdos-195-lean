import Erdos195.ShoalSites

/-! # Pigeonholing a single signed step family -/

namespace Erdos195.Shoal
open Finset Surge Tide Beacon

def core (p : Ranking) (V : ℕ → ℕ) (z : ℤ) (L : ℕ) : Pattern := fun j x =>
  0 < x*z ∧ (L:ℤ)*V j*|z*2^j| ≤ |x| ∧ Desc p x (z*2^j)

def Crowd (p : Ranking) (Γ V : ℕ → ℕ) (z : ℤ) :=
  ∀ L : ℕ, Thick Γ (core p V z L)

def factors (h : ℕ) := (Icc (-(2^h):ℤ) (2^h)).erase 0

def aperture (J : ℕ) (F : ℕ → ℕ) := fun j => F (j/(J+1))

variable {J Q R b h L : ℕ} {u V F Γ : ℕ → ℕ} {p : Ranking} {B : Tags} {z : ℤ}

private theorem hide (S : Finset ℤ) (h : ∀ z ∈ S, ¬Crowd p Γ V z) :
    ∃ (L : ℕ) (B : Tags), 1 ≤ L ∧ Dues Γ B ∧
      ∀ z ∈ S, ∀ j, sites (core p V z L) j ⊆ B j := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,fun _ => ∅,le_rfl,by simp [Dues,Cheap],by simp⟩
  | @insert z S _ ih =>
    have hh := h z (mem_insert_self _ _)
    obtain ⟨m,hm⟩ := not_forall.mp hh
    have hs : Dues Γ (sites (core p V z m)) := not_not.mp hm
    obtain ⟨n,C,hn,hc,ht⟩ := ih (fun y hy => h y (mem_insert_of_mem hy))
    let A := sites (core p V z m)
    refine ⟨m+n,fun j => A j ∪ C j,by omega,?_,?_⟩
    · apply (Branch.cheap_add hs hc).of_nonneg_of_le (fun _ => by positivity)
      intro i
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (show Γ i*(A i ∪ C i).card ≤ Γ i*(A i).card + Γ i*(C i).card by
        rw [←Nat.left_distrib];exact Nat.mul_le_mul_left _ (card_union_le _ _))
    intro y hy j
    have inc (a : ℕ) (ha : a ≤ m+n) :
        sites (core p V y (m+n)) j ⊆ sites (core p V y a) j := by
      apply sites_mono
      rintro x ⟨hx,he,hd⟩
      exact ⟨hx,le_trans (by gcongr) he,hd⟩
    rcases mem_insert.mp hy with rfl|hy
    · exact (inc m (by omega)).trans subset_union_left
    exact (inc n (by omega)).trans ((ht y hy j).trans subset_union_right)

theorem cover_crowd {I : ℕ} (hs : Slow Γ I) (hf : ∀ j, 1 ≤ F j)
    (no : ∀ {L B}, posted p J h L F B → posted (rev p) J h L F (transpose B) →
      ¬Summable (loadAt Γ B)) :
    ∃ z ∈ factors h, Crowd p Γ (aperture J F) z := by
  by_contra! hbad
  obtain ⟨L,B,hl,hh,hB⟩ := hide _ hbad
  apply no (L := L) _ _ (hh.summable hs)
  · intro x z i hz hu hx hd
    have hv := hf (i/(J+1))
    have ht : 0 < x := lt_of_lt_of_le (by positivity) hx
    have hm : z ∈ factors h := mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,hu⟩⟩
    have h₀ : core p (aperture J F) z L i x := by
      refine ⟨mul_pos ht hz,?_,hd⟩
      rw [abs_of_pos (by positivity : 0 < z*2^i),abs_of_pos ht]
      exact hx
    exact ⟨x%2^i,hB z hm i (record h₀),Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by simp))⟩
  intro x z i hz hu hx hd
  have hv := hf (i/(J+1))
  have ht : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hm : -z ∈ factors h := mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have h₀ : core p (aperture J F) (-z) L i (-x) := by
    refine ⟨by rw [neg_mul_neg];exact mul_pos ht hz,?_,?_⟩
    · rw [neg_mul,abs_neg,abs_neg,abs_of_pos (by positivity : 0 < z*2^i),abs_of_pos ht]
      exact hx
    simpa only [Desc,rev,neg_add,mul_neg,neg_mul] using hd
  have he : 2^i ∣ -x-(-x)%2^i := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by simp))
  exact ⟨-((-x)%2^i),mem_image.mpr ⟨_,hB (-z) hm i (record h₀),rfl⟩,
    by rw [show x- -((-x)%2^i) = -(-x-(-x)%2^i) by ring];exact dvd_neg.mpr he⟩

theorem Mint.crowd (v : Mint J Q R b h u F Γ) (hs : Slow Γ J)
    (hp : Function.Injective p) (h4 : FourFree p) :
    ∃ z ∈ factors h, Crowd p Γ (aperture J F) z :=
  cover_crowd hs v.road.pos (fun east west => v.breakdown hp h4 east west)

end Erdos195.Shoal

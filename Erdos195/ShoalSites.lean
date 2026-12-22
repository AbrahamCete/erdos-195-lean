import Erdos195.ShoalDues

/-! # Counting occupied residues, not counting witnesses -/

namespace Erdos195.Shoal
open Finset Surge

abbrev Pattern := ℕ → ℤ → Prop

noncomputable def sites (P : Pattern) : Tags := by
  classical
  exact fun j => (Ico (0:ℤ) (2^j)).filter fun r => ∃ x, P j x ∧ 2^j ∣ x-r

def Thick (Γ : ℕ → ℕ) (P : Pattern) := ¬Dues Γ (sites P)

variable {Γ Δ : ℕ → ℕ} {P P' : Pattern} {j m : ℕ} {x r : ℤ}

theorem mem_sites :
    r ∈ sites P j ↔ (0 ≤ r ∧ r < 2^j) ∧ ∃ x, P j x ∧ 2^j ∣ x-r := by
  classical
  simp only [sites,mem_filter,mem_Ico]

theorem record (h : P j x) : x%2^j ∈ sites P j := by
  refine mem_sites.mpr ⟨⟨Int.emod_nonneg _ (by positivity),Int.emod_lt_of_pos _ (by positivity)⟩,
    x,h,x/2^j,?_⟩
  linarith [Int.emod_add_mul_ediv x (2^j)]

theorem sites_mono (h : ∀ x, P j x → P' j x) : sites P j ⊆ sites P' j := by
  intro r hr
  obtain ⟨hb,x,hx,he⟩ := mem_sites.mp hr
  exact mem_sites.mpr ⟨hb,x,h _ hx,he⟩

theorem site_rep (h : r ∈ sites P j) : ∃ x, P j x ∧ x%2^j = r := by
  obtain ⟨hb,x,hx,he⟩ := mem_sites.mp h
  exact ⟨x,hx,(Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.emod_eq_zero_of_dvd he)).trans (Int.emod_eq_of_lt hb.1 hb.2)⟩

theorem sites_map (f : ℤ → ℤ) (hf : ∀ x y, (2:ℤ)^(j+m) ∣ f x-f y → 2^j ∣ x-y)
    (h : ∀ x, P j x → P' (j+m) (f x)) :
    (sites P j).card ≤ (sites P' (j+m)).card := by
  classical
  have hh (r : ℤ) : ∃ x, r ∈ sites P j → P j x ∧ x%2^j = r := by
    by_cases hr : r ∈ sites P j
    · obtain ⟨x,hx⟩ := site_rep hr
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun h => False.elim (hr h)⟩
  choose v hv using hh
  apply card_le_card_of_injOn (fun r => f (v r)%2^(j+m))
  · exact fun r hr => record (h _ (hv r hr).1)
  intro r hr s hs eq
  have he := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq)
  have he' := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.emod_eq_zero_of_dvd (hf (v r) (v s) he))
  exact (hv r hr).2.symm.trans (he'.trans (hv s hs).2)

theorem Thick.lift (t : Thick Γ P) (hw : ∀ j, Γ j ≤ Δ (j+m))
    (hc : ∀ j, (sites P j).card ≤ (sites P' (j+m)).card) : Thick Δ P' := by
  intro he
  apply t
  apply (Branch.cheap_shift he m).of_nonneg_of_le (fun _ => by positivity)
  intro i
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul (hw i) (hc i))
    (by positivity)

theorem Thick.mono (t : Thick Γ P) (h : ∀ j x, P j x → P' j x) : Thick Γ P' :=
  t.lift (m := 0) (fun _ => le_rfl) fun j => card_le_card (sites_mono (h j))

end Erdos195.Shoal

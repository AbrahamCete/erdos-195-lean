import Erdos195.EscapeRoll

/-! # The 2-adic limit and a quantitative obstruction to linear contacts -/

namespace Erdos195.Escape

/-- All fixed linear time budgets select the same compatible system
of residues, up to finitely many exceptions for each precision. -/
def Funnel (p : Ranking) : Prop :=
  ∃ r : ℕ → ℤ, ∀ k : ℕ, 0 ≤ r k ∧ r k < 2^k ∧ r (k+1)%2^k = r k ∧
    Channel p (2^k) (r k)

/-- Uniform local multiplicity: after discarding a bounded initial region,
each interval of any fixed length has at most M linear contacts. Only
the initial region is allowed to depend on the length and budget. -/
def Cluster (p : Ranking) (M : ℕ) : Prop :=
  ∀ D H : ℕ, ∃ T : ℤ, ∀ a : ℤ, T ≤ a → ∀ s : Finset ℤ,
    (∀ x ∈ s, a ≤ x ∧ x ≤ a+H ∧ (p x:ℤ) ≤ D*x) → s.card ≤ M

variable {p : Ranking} {M N : ℕ}

theorem Road.funnel (h : Road p) : Funnel p := by
  by_cases he : ∀ D : ℕ, ∃ U : ℤ, ∀ x : ℤ, U ≤ x → D*x < (p x:ℤ)
  · refine ⟨fun _ => 0,fun k => ⟨le_rfl,by positivity,by simp,fun D => ?_⟩⟩
    obtain ⟨U,hu⟩ := he D
    exact ⟨U,fun x hx hp => (not_lt_of_ge hp (hu x hx)).elim⟩
  push Not at he
  obtain ⟨D,hD⟩ := he
  choose r hr hu hc using h.channel
  refine ⟨r,fun k => ⟨hr k,hu k,?_,hc k⟩⟩
  obtain ⟨T,ht⟩ := hc k D
  obtain ⟨S,hs⟩ := hc (k+1) D
  obtain ⟨x,hx,hp⟩ := hD (max T S)
  have he : (2:ℤ)^k ∣ x-r (k+1) :=
    dvd_trans (pow_dvd_pow _ (Nat.le_succ k)) (hs x (by omega) hp)
  have eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.dvd_iff_emod_eq_zero.mp he)
  rw [← eq,Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.dvd_iff_emod_eq_zero.mp (ht x (by omega) hp)),Int.emod_eq_of_lt (hr k) (hu k)]

theorem Funnel.single (h : Funnel p) : Cluster p 1 := by
  intro D H
  obtain ⟨r,hr⟩ := h
  obtain ⟨T,ht⟩ := (hr H).2.2.2 D
  have hh : (H:ℤ) < 2^H := by exact_mod_cast Nat.lt_two_pow_self (n := H)
  refine ⟨T,fun a ha s hs => Finset.card_le_one.mpr (fun x hx y hy => ?_)⟩
  obtain ⟨h₁,h₂,h₃⟩ := hs x hx
  obtain ⟨h₄,h₅,h₆⟩ := hs y hy
  have hd := Int.dvd_sub (ht x (by omega) h₃) (ht y (by omega) h₆)
  have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega,by omega⟩)
  omega

private theorem half {i : ℤ} (h : Cluster (child p i) M) (D H : ℕ) :
    ∃ T : ℤ, ∀ a : ℤ, T ≤ a → ∀ s : Finset ℤ,
      (∀ x ∈ s, a ≤ x ∧ x ≤ a+H ∧ (p x:ℤ) ≤ D*x ∧ x%2 = i) → s.card ≤ M := by
  obtain ⟨U,hu⟩ := h (3*D) H
  refine ⟨max 4 (2*U+1),fun a ha s hs => ?_⟩
  let f (x : ℤ) := x/2
  have hf : Set.InjOn f ↑s := by
    intro x hx y hy hh
    have := hs x hx
    have := hs y hy
    unfold f at hh
    omega
  rw [← Finset.card_image_of_injOn hf]
  apply hu (a/2) (by omega)
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hl,hh,hp,he⟩ := hs x hx
  unfold f child
  refine ⟨by omega,by omega,?_⟩
  rw [show 2*(x/2)+i = x by omega]
  push_cast
  rw [show 3*(D:ℤ)*(x/2) = D*(3*(x/2)) by ring]
  exact hp.trans (mul_le_mul_of_nonneg_left (by omega) (by positivity))

theorem Cluster.join (h : Cluster (child p 0) M) (g : Cluster (child p 1) N) :
    Cluster p (M+N) := by
  intro D H
  obtain ⟨T,ht⟩ := half h D H
  obtain ⟨U,hu⟩ := half g D H
  refine ⟨max T U,fun a ha s hs => ?_⟩
  rw [← Finset.card_filter_add_card_filter_not (s := s) (fun x => x%2 = 0)]
  refine Nat.add_le_add (ht a (by omega) _ ?_) (hu a (by omega) _ ?_)
  · intro x hx
    obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
    have := hs x hx
    omega
  · intro x hx
    obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
    have := hs x hx
    omega

end Erdos195.Escape

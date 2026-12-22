import Erdos195.ShoalShade

/-! # Comparison finance, uniform in the ranking -/

namespace Erdos195.Shoal
open Finset Branch Rill

variable {J Q R b h n L i k : ℕ} {u F Γ : ℕ → ℕ} {p : Ranking} {B : Tags}
  {x r : ℤ}

structure Mint (J Q R b h : ℕ) (u F Γ : ℕ → ℕ) extends Kit J Q R b h where
  road : Road J Q R u F Γ
  ready : ∀ s : Finset ℕ, (∀ i ∈ s, b ≤ i) →
    64*(Q:ℝ)*(∑ i ∈ s, toll Q R u F i) ≤ 1

theorem Road.mint (w : Road J Q R u F Γ) : ∃ b h, Nonempty (Mint J Q R b h u F Γ) := by
  obtain ⟨b,hb⟩ := w.enough (64*Q)
  let Z : ℤ := 10^6+100*(2^J+18)
  let W : ℤ := fan*(Q:ℤ)^b
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt (max (fan*price Z) (price W)) (by decide : (1:ℤ)<2)
  exact ⟨b,h,⟨⟨⟨Z,W,w.big,w.width,w.words,w.base,by unfold Z;omega,le_rfl,
    by unfold Z;exact le_add_of_nonneg_right (by positivity),(le_max_left _ _).trans hh.le,(le_max_right _ _).trans hh.le⟩,w,hb⟩⟩⟩

/-- All small-mass cells receive comparisons whenever their ordinary
height invoice is met, with the *same* invoice on both sides. -/
def Cash (J h L : ℕ) (F Γ : ℕ → ℕ) (M : Budget) (E : ℝ) :=
  ∀ (p : Ranking) (B : Tags), Function.Injective p → FourFree p → posted p J h L F B →
    ∀ (k : ℕ) (r x : ℤ), Small Γ (shade B k r) E → fee M k ≤ 2^k*x+r →
      ∃ D : ℤ, 6*(2^k*x+r) ≤ 2^k*D ∧ Ticket (zoom p k r) x D

theorem Mint.cash (v : Mint J Q R b h u F Γ) (L : ℕ) :
    ∃ (M : Budget) (E : ℝ), 10^26 ≤ M.scale ∧ 1 < E ∧ Cash J h L F Γ M E := by
  let C := pad h L
  let H := 6*C*Q*Q
  let w := v.road
  obtain ⟨m,hm⟩ := w.enough (64*H)
  let A := h+b+m
  refine ⟨fund J C A (F 0),factor Q H h,by unfold fund;norm_num;positivity, factor_large _ _ _,?_⟩
  intro p B hp h4 hB k r x hs hx
  obtain ⟨n,hn,hu,hd⟩ := w.spend (C := C) (by unfold C pad;exact Nat.succ_le_of_lt (by positivity)) A k _ hx
  have hh : Carry Q b n (H*F n) (damage J Q R h u (shade B k r)) := by
    refine w.carry hs (by unfold A at hn;omega) (v.ready _ (fun i hi => (mem_Ico.mp hi).1)) ?_
    have he := hm {n} (by simp;unfold A at hn;omega)
    rwa [sum_singleton] at he
  have basin := hB.basin w v.toKit hp h4 (by unfold A at hn;omega) hu
  exact ⟨_,hd,basin.ticket v.toKit w.trim hh (w.clear (factor_large _ _ _) hs)⟩

end Erdos195.Shoal

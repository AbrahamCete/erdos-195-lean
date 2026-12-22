import Erdos195.JettyRestart
import Erdos195.ReefRule

/-! # Online exclusions of 40-bit words

At each node the bad set can be chosen afresh. Its at most 2048
members are arbitrary: no balance or free low digits need be stipulated.
-/

namespace Erdos195.Jetty
open Erdos195.Span Swell Finset

/-- The good predicate sees exactly the completed prefix. In the last
field the origin of the next word may be any lift of the current prefix. -/
structure Code where
  good : ℕ → ℤ → Prop
  localize : ∀ {i : ℕ} {x y : ℤ}, (2:ℤ)^(40*(i+1)) ∣ x-y → (good i x ↔ good i y)
  keep : ∀ (i : ℕ) (r : ℤ), ∃ F : Bits, wt F ≤ 2048 ∧
    ∀ x ∈ row Q, x ∉ F → good i (r+2^(40*i)*x)

namespace Code
variable (a : Code)

private theorem spare (F : Bits) (hf : wt F ≤ 2048) :
    ∃ x ∈ row 2049, 4*x ∉ F := by
  by_contra! h
  have hh : (row 2049).card ≤ F.card :=
    card_le_card_of_injOn (fun x => 4*x) (fun x hx => h _ hx) (by
      intro i _ j _ he
      simp only at he
      omega)
  norm_num [wt,row,Int.card_Ico] at hf hh
  omega

def rule : Reef.Rule 40 where
  size := by decide
  good := a.good
  localize := a.localize
  complete := by
    intro i r
    obtain ⟨F,hF,h⟩ := a.keep i r
    obtain ⟨x,hx,hx'⟩ := spare F hF
    refine ⟨x,?_⟩
    rw [pow_add,mul_assoc]
    exact h _ (mem_row.mpr (by have := mem_row.mp hx;unfold Q;omega)) hx'

private theorem inject {x y z : ℤ} (hz : Odd z) (hx : x ∈ row Q) (hy : y ∈ row Q)
    (he : (z*x)%Q=(z*y)%Q) : x=y := by
  have h : Q ∣ z*(y-x) := by
    rw [mul_sub]
    exact Int.modEq_iff_dvd.mp he
  have hh : IsCoprime Q z := by
    obtain ⟨u,hu⟩ := hz
    exact IsCoprime.pow_left (m := 40) (show IsCoprime (2:ℤ) z from ⟨-u,1,by rw [hu];ring⟩)
  have he' : x%Q=y%Q := Int.modEq_iff_dvd.mpr (hh.dvd_of_dvd_mul_left h)
  obtain ⟨hx,hx'⟩ := mem_row.mp hx
  obtain ⟨hy,hy'⟩ := mem_row.mp hy
  rwa [Int.emod_eq_of_lt hx hx',Int.emod_eq_of_lt hy hy'] at he'

theorem rich : Rich a.rule.guide := by
  rintro _ r z ⟨i,rfl⟩ hz
  obtain ⟨F,hF,h⟩ := a.keep i r
  let G := (row Q).filter fun x => (z*x)%Q ∈ F
  have hc : G.card ≤ F.card := card_le_card_of_injOn (fun x => (z*x)%Q)
    (fun x hx => (mem_filter.mp hx).2) fun x hx y hy he =>
      inject hz (mem_filter.mp hx).1 (mem_filter.mp hy).1 he
  refine ⟨G,by unfold wt at hF ⊢;omega,?_⟩
  intro x hx hg
  have hw : (z*x)%Q ∈ row Q := mem_row.mpr
    ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  have he := h _ hw (fun hm => hg (mem_filter.mpr ⟨hx,hm⟩))
  let y := r+2^(40*i)*z*x
  have hu : a.rule.good i y := by
    apply (a.localize _).mpr he
    refine ⟨z*x/Q,?_⟩
    unfold y
    rw [Nat.mul_succ,pow_add]
    change _ = (2:ℤ)^(40*i)*Q*_
    linear_combination -(2:ℤ)^(40*i) * Int.emod_add_mul_ediv (z*x) Q
  change a.rule.cost (40*i+40) y ≤ a.rule.cost (40*i) r
  rw [←Nat.mul_succ,a.rule.atBlock,a.rule.atBlock,(a.rule.count i y).2 hu,
    a.rule.same (show (2:ℤ)^(40*i) ∣ y-r from ⟨z*x,by unfold y;ring⟩)]

end Code

end Erdos195.Jetty

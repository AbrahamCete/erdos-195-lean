import Erdos195.StackStart

/-! # A common split with arbitrarily large full rectangles of failures -/

namespace Erdos195.Stack

open Beacon Finset

def Uniform (K : ℕ) (p : Ranking) (F : ℤ → ℤ → Prop) :=
  Grid K (fun a b => F a b ∧ p a < p b) ∨ Grid K (fun a b => F a b ∧ p b < p a)

variable {K : ℕ} {p : Ranking} {V R j : ℤ} {F G : ℤ → ℤ → Prop}

theorem Uniform.mono (h : Uniform K p F) (e : ∀ a b, F a b → G a b) :
    Uniform K p G := by
  rcases h with h | h
  · exact .inl (h.mono fun a b he => ⟨e a b he.1,he.2⟩)
  · exact .inr (h.mono fun a b he => ⟨e a b he.1,he.2⟩)

theorem Grid.uniform (g : Grid (2*K) F) (hk : 1 ≤ K) (hp : Function.Injective p)
    (ne : ∀ a b, F a b → a ≠ b) : Uniform K p F := by
  classical
  obtain ⟨A,B,ha,hb,h⟩ := g
  let L (b : ℤ) := A.filter (fun a => p a < p b)
  let C := B.filter (fun b => K ≤ (L b).card)
  by_cases e : K ≤ C.card
  · obtain ⟨b,he,hm⟩ := exists_min_image C p (card_pos.mp (by omega))
    obtain ⟨_,hl⟩ := mem_filter.mp he
    left
    refine ⟨L b,C,hl,e,?_⟩
    intro x hx y hy
    obtain ⟨hx',ht⟩ := mem_filter.mp hx
    exact ⟨h x hx' y (mem_filter.mp hy).1,ht.trans_le (hm _ hy)⟩
  · let D := B \ C
    have hd : K ≤ D.card := by have := le_card_sdiff C B; unfold D; omega
    obtain ⟨b,he,hm⟩ := exists_max_image D p (card_pos.mp (by omega))
    obtain ⟨he',hn⟩ := mem_sdiff.mp he
    have hl : (L b).card < K := lt_of_not_ge (fun hh => hn (mem_filter.mpr ⟨he',hh⟩))
    right
    refine ⟨A \ L b,D,by have := le_card_sdiff (L b) A; omega,hd,?_⟩
    intro x hx y hy
    obtain ⟨hx',ht⟩ := mem_sdiff.mp hx
    have lt : p b < p x := (lt_or_gt_of_ne (hp.ne (ne _ _ (h x hx' b he')))).resolve_left
      (fun he => ht (mem_filter.mpr ⟨hx',he⟩))
    exact ⟨h x hx' y (mem_sdiff.mp hy).1,(hm _ hy).trans_lt lt⟩

def Active (p : Ranking) (u : ℤ → ℤ) (V R j a b : ℤ) :=
  a%2=j ∧ b%2≠j ∧ Far V R (u a) (u b) ∧ ¬Safe p a b

def Quiet (K : ℕ) (p : Ranking) (V R : ℤ) := ∀ (k : ℕ) (r : ℤ),
  ∃ j : ℤ, (0 ≤ j ∧ j < 2) ∧ Thin K
    (Active (zoom p k r) (fun x => 2^k*x+r) V R j)

theorem Quiet.rev (h : Quiet K p V R) : Quiet K (Beacon.rev p) V R := by
  intro k r
  obtain ⟨i,hi,f⟩ := h k (-r)
  refine ⟨1-i,⟨by omega,by omega⟩,?_⟩
  rintro ⟨A,B,ha,hb,g⟩
  let u (x : ℤ) := -x
  have inv : Function.Injective u := neg_injective
  apply f
  refine ⟨B.image u,A.image u,by rwa [card_image_of_injective _ inv],
    by rwa [card_image_of_injective _ inv],?_⟩
  intro x hx y hy
  obtain ⟨b,hb',rfl⟩ := mem_image.mp hx
  obtain ⟨a,ha',rfl⟩ := mem_image.mp hy
  obtain ⟨he,hz,hf,hn⟩ := g a ha' b hb'
  refine ⟨by unfold u; omega,by unfold u; omega,?_,?_⟩
  · dsimp [u]
    rw [mul_neg,mul_neg,show -(2^k*b)+ -r = -(2^k*b+r) by omega,
      show -(2^k*a)+ -r = -(2^k*a+r) by omega]
    dsimp only at hf
    rcases hf with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact .inr ⟨by omega,by rw [mul_neg]; omega⟩
    · exact .inl ⟨by omega,by rw [mul_neg]; omega⟩
  · intro hs
    have eq (x : ℤ) : zoom p k (-r) (u x) = zoom (Beacon.rev p) k r x := by
      unfold zoom Beacon.rev u
      rw [mul_neg,neg_add]
    unfold Safe at hs
    rw [show 2*u a-u b = u (2*a-b) by unfold u; omega,
      show 2*u b-u a = u (2*b-a) by unfold u; omega] at hs
    simp only [eq] at hs
    exact hn ⟨hs.2,hs.1⟩

theorem Quiet.localLaw (h : Quiet K p V R) : Local K p id V R := by
  intro k r H U _
  obtain ⟨i,hi,f⟩ := h k r
  exact ⟨i,hi,fun g => f (g.mono fun _ _ e =>
    ⟨e.1,e.2.1,Or.inl ⟨e.2.2.1,e.2.2.2.1⟩,e.2.2.2.2.2⟩)⟩

theorem Quiet.root (h : Quiet K p V R) :
    ∃ j : ℤ, (0 ≤ j ∧ j < 2) ∧ Thin K (Active p id V R j) := by
  simpa [show zoom p 0 0 = p by funext x; simp [zoom],id] using! h 0 0

theorem no_quiet (hp : Function.Injective p) (hv : 1 ≤ V) (hr : 64 ≤ R) :
    ¬Quiet K p V R := by
  intro h
  obtain ⟨i,hi,f⟩ := h.root
  apply startup hp hv hr h.localLaw h.rev.localLaw hi
  · exact fun g => f (g.mono fun _ _ e =>
      ⟨e.1,e.2.1,Or.inl ⟨e.2.2.1,e.2.2.2.1⟩,e.2.2.2.2.2⟩)
  · rintro ⟨A,B,ha,hb,g⟩
    apply f
    refine ⟨B.image Neg.neg,A.image Neg.neg,by rwa [card_image_of_injective _ neg_injective],
      by rwa [card_image_of_injective _ neg_injective],?_⟩
    intro x hx y hy
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hx
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hy
    obtain ⟨he,hz,hv',hr',_,hn⟩ := g a ha' b hb'
    change V ≤ a at hv'
    change R*a ≤ b at hr'
    refine ⟨by omega,by omega,.inr ⟨by simp; omega,by simp [mul_neg]; omega⟩,?_⟩
    intro hs
    unfold Safe at hs
    rw [show 2*(-a)- -b = -(2*a-b) by omega,
      show 2*(-b)- -a = -(2*b-a) by omega] at hs
    exact hn ⟨hs.2,hs.1⟩

theorem sheets (hp : Function.Injective p) (hk : 1 ≤ K) (hv : 1 ≤ V) (hr : 64 ≤ R) :
    ∃ (k : ℕ) (r : ℤ), ∀ j : ℤ, 0 ≤ j ∧ j < 2 →
      Uniform K (zoom p k r) (Active (zoom p k r) (fun x => 2^k*x+r) V R j) := by
  by_contra! h
  apply no_quiet (K := 2*K) hp hv hr
  intro k r
  obtain ⟨i,hi,t⟩ := h k r
  exact ⟨i,hi,fun g => t (g.uniform hk (zoom_inj hp _ _)
    (fun a b e he => e.2.1 (he ▸ e.1)))⟩

end Erdos195.Stack

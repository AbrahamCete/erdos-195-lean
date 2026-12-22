import Erdos195.SpanLattice

/-! # Common signs for all tariffs, lattices, multipliers and time cuts -/

namespace Erdos195.Span
open Surge

variable {p : Ranking} {K J N j I n : ℕ} {a f : ℕ → ℕ} {s r b d e L M x t : ℤ}

theorem Hit.weaken (h : Hit p K s r d a J N L j x t) (hd : e ∣ d) (hb : e ∣ r-b)
    (ha : ∀ i, f i ≤ a i) (hi : I ≤ J) (hn : n ≤ N) (hm : 1 ≤ M) (hl : M ≤ L) :
    Hit p K s b e f I n M j x t := by
  refine ⟨hi.trans h.mesh,?_,(mul_dvd_mul_right hd _).trans h.stride,h.dist,h.forward,
    ?_,hn.trans h.late,h.back⟩
  · rw [show x-b=x-r+(r-b) by omega]
    exact dvd_add (hd.trans h.base) hb
  · have := h.forward
    apply h.cost.weaken (by positivity) _ h.dist.le le_rfl
    exact mul_le_mul_of_nonneg_right (mul_le_mul hl
      (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (ha _)) (by positivity) (by omega)) this.le

def Fires (p : Ranking) (K : ℕ) (s r d : ℤ) := ∀ a : ℕ → ℕ, Cheap a →
  ∀ (J N : ℕ) (L : ℤ), 1 ≤ L → ∃ (j : ℕ) (x t : ℤ), Hit p K s r d a J N L j x t

theorem Fires.down (h : Fires p K s r d) (hd : e ∣ d) (hb : e ∣ r-b) : Fires p K s b e := by
  intro a ha J N L hL
  obtain ⟨j,x,t,w⟩ := h _ ha J N L hL
  exact ⟨j,x,t,w.weaken hd hb (fun _ => le_rfl) le_rfl le_rfl hL le_rfl⟩

theorem side (hp : Function.Injective p) (h4 : FourFree p) (hk : threshold ≤ K)
    (r d : ℤ) (hd : 0 < d) : Fires p K 1 r d ∨ Fires p K (-1) r d := by
  by_contra! h
  unfold Fires at h
  push Not at h
  obtain ⟨⟨a,ha,J,N,L,hL,hp'⟩,⟨f,hf,I,n,M,hM,hn⟩⟩ := h
  obtain ⟨s,j,x,t,hs,h⟩ :=
    lattice hp h4 hk r d hd (Branch.cheap_add ha hf) (max J I) (max N n)
      (by omega : 1 ≤ max L M)
  rcases hs with rfl|rfl
  · exact hp' j x t (h.weaken (dvd_refl _) (by simp) (by intro;omega) (by omega) (by omega)
      hL (by omega))
  · exact hn j x t (h.weaken (dvd_refl _) (by simp) (by intro;omega) (by omega) (by omega)
      hM (by omega))

def AllAt (p : Ranking) (K : ℕ) (s r : ℤ) := ∀ d : ℤ, 0 < d → Fires p K s r d

theorem ray (hp : Function.Injective p) (h4 : FourFree p) (hk : threshold ≤ K) (r : ℤ) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ AllAt p K s r := by
  by_cases h : ∀ d : ℤ, 0 < d → Fires p K 1 r d
  · exact ⟨1,.inl rfl,h⟩
  push Not at h
  obtain ⟨d,hd,h⟩ := h
  refine ⟨-1,.inr rfl,fun e he => ?_⟩
  rcases side hp h4 hk r (d*e) (mul_pos hd he) with h'|h'
  · exact (h (h'.down (dvd_mul_right _ _) (by simp))).elim
  · exact h'.down (dvd_mul_left _ _) (by simp)

/-- Every lattice contains a sublattice on which all anchors share a sign. -/
theorem grove (hp : Function.Injective p) (h4 : FourFree p) (hk : threshold ≤ K)
    (r e : ℤ) (he : 0 < e) :
    ∃ b q s : ℤ, e ∣ b-r ∧ e ∣ q ∧ 0 < q ∧ (s=1 ∨ s= -1) ∧
      ∀ a : ℤ, q ∣ a-b → AllAt p K s a := by
  by_cases h : ∀ a : ℤ, e ∣ a-r → AllAt p K 1 a
  · exact ⟨r,e,1,by simp,dvd_refl _,he,.inl rfl,h⟩
  push Not at h
  obtain ⟨b,hb,h⟩ := h
  unfold AllAt at h
  push Not at h
  obtain ⟨d,hd,h⟩ := h
  refine ⟨b,d*e,-1,hb,dvd_mul_left _ _,mul_pos hd he,.inr rfl,fun a ha => ?_⟩
  obtain ⟨s,hs,hg⟩ := ray hp h4 hk a
  rcases hs with rfl|rfl
  · exact (h ((hg d hd).down (dvd_refl _) ((dvd_mul_right _ _).trans ha))).elim
  · exact hg

/-- Either a four, or sub-square-root returns for the original permutation
at cofinally many meshes in every nested progression on a common subgrid. -/
theorem permutation (f : ℕ ≃ ℤ) :
    HasMonotoneAP f 4 ∨ ∀ (r e : ℤ), 0 < e →
      ∃ b q s : ℤ, e ∣ b-r ∧ e ∣ q ∧ 0 < q ∧ (s=1 ∨ s= -1) ∧
        ∀ a : ℤ, q ∣ a-b → AllAt f.symm threshold s a :=
  or_iff_not_imp_left.mpr fun h => grove f.symm.injective ((fourFree_iff f).mpr h) le_rfl

/-- A direct form with no logarithmic prices. The exponent on height,
relative to the exponent on step, is exactly 1/2 − 2⁻¹⁸. -/
theorem sub_square (hp : Function.Injective p) (h4 : FourFree p) (r : ℤ) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ ∀ d : ℤ, 0 < d → ∀ M N : ℕ,
      ∃ x t : ℤ, d ∣ x-r ∧ d ∣ t ∧ (M:ℤ) < s*x ∧ 0 < s*t ∧
        (((M:ℤ)+1)*(s*t))^(4*threshold) ≤ (s*x)^(2*threshold-1) ∧
        N ≤ p (x+2*t) ∧ p (x+2*t) < p (x+t) ∧ p (x+t) < p x := by
  obtain ⟨s,hs,h⟩ := ray hp h4 (K := threshold) le_rfl r
  refine ⟨s,hs,fun d hd M N => ?_⟩
  obtain ⟨j,x,t,w⟩ := h d hd (fun _ => 0) (by simp [Cheap]) 0 N
    ((M:ℤ)+1) (by omega)
  have hc := w.cost
  have hh := w.height (by unfold threshold;decide) (by omega)
  simp only [pow_zero,mul_one] at hc hh
  have := le_mul_of_one_le_right (by omega : (0:ℤ) ≤ M+1)
    (show 1 ≤ d*2^j from mul_pos hd (by positivity))
  exact ⟨x,t,w.base,(dvd_mul_right _ _).trans w.stride,by omega,w.forward,hc,w.late,w.back⟩

end Erdos195.Span

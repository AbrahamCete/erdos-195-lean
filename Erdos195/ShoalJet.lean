import Erdos195.SpanLine

/-! # A bounded telescope replaces the global compass assumption

Only one extra outgoing step is needed, to choose a low representative
separately in each residue for the startup of the returning tree.
-/

namespace Erdos195.Shoal
open Beacon Chord Branch

def jump : ℤ := 2^32

structure Ticket (p : Ranking) (x D : ℤ) : Prop where
  short : Flare.Access p (x-100) 0 D
  choose : p x < p (x+jump) ∨ p (x+jump) < p (x+jump+jump)
  leave : ∀ {y : ℤ}, x < y → y-x ≤ D → x%2 ≠ y%2 →
    p x < p (x+jump) → p (y-1) < p y → p x < p y

structure Rich (p : Ranking) : Prop where
  inj : Function.Injective p
  free : FourFree p
  late : ∃ T : ℤ, ∀ x ≥ T, ∃ D : ℤ, 3*x ≤ D ∧ Ticket p x D

variable {p : Ranking} {j : ℤ}

theorem Rich.phase (h : Rich p) : ∃ j, Phase p j := by
  obtain ⟨A,ha⟩ := h.late
  obtain ⟨B,hb⟩ := fixed_turn h.inj h.free
  let T := max A B
  have hh (U : ℤ) : Flat p T U 1 := by
    intro x d hx hd _ hd'
    rw [show d=1 by omega]
    obtain ⟨D,hD,w⟩ := ha x ((le_max_left _ _).trans hx.1)
    have h₁ := (hb x ((le_max_right _ _).trans hx.1) D 0 hD w.short).1
    have h₂ := w.short.either (by omega : x-100 ≤ x)
    unfold Fast
    unfold Flare.Rise at h₂
    unfold Tide.Asc at h₁
    rw [show x+2*1=x+1+1 by omega] at h₁
    tauto
  have he (x : ℤ) (hx : T ≤ x) := (hh x).phase (by decide : (0:ℤ) < 1)
    one le_rfl ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ (show x=T+1*(x-T) by ring)
  by_cases hf : Fast p 1 T
  · refine ⟨T%2,⟨by omega,by omega⟩,T,?_⟩
    intro x hx
    rw [he x hx]
    unfold Fast at hf ⊢
    split <;> omega
  · refine ⟨1-T%2,⟨by omega,by omega⟩,T,?_⟩
    intro x hx
    rw [he x hx]
    unfold Fast at hf ⊢
    split <;> omega

theorem Rich.rebound (h : Rich p) {a b : ℤ} (he : p a < p b)
    (ht : p (2*b-a) < p (3*b-2*a)) : p (2*b-a) < p b := by
  have hn : a ≠ b := by rintro rfl;omega
  exact (lt_or_gt_of_ne (h.inj.ne (show 2*b-a ≠ b by omega))).resolve_right
    (fun hb => h.free a b he hb ht)

theorem Rich.jet (h : Rich p) (f : Phase p j) : Jet p j := by
  obtain ⟨A,ha⟩ := h.late
  obtain ⟨B,hb⟩ := f.eventual
  let S := Finset.Icc (-jump) jump
  obtain ⟨W,hW⟩ := prior h.inj (S.sup p+1)
  let T := max (max A B) (max W (jump+1))
  have hg : jump=4294967296 := by decide
  refine ⟨T,by unfold T;omega,?_⟩
  intro b hT hp a hj
  have ht : A ≤ b ∧ B ≤ b ∧ W ≤ b ∧ jump < b := by unfold T at hT;omega
  let u := a%jump
  have hu : 0 ≤ u ∧ u < jump :=
    ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  have hv : u%2=a%2 := by unfold u;rw [hg];omega
  have hs : jump ∣ u-a := ⟨-(a/jump),by unfold u;rw [mul_neg];linarith [Int.emod_add_mul_ediv a jump]⟩
  have hw (z : ℤ) (he : z=u ∨ z=u-jump)
      (hx : p (2*b-z) < p (2*b-z+jump)) :
      z ≤ T ∧ (2:ℤ)^32 ∣ z-a ∧ p (2*b-z) < p b := by
    have hm := Finset.le_sup (f := p) (show z ∈ S from Finset.mem_Icc.mpr (by omega))
    have h₁ : p z < p b := lt_of_le_of_lt hm (hW _ ht.2.2.1)
    have hz : z%2 = j := by
      rcases he with rfl|rfl
      · exact hv.trans hj
      rw [hg];omega
    have := f.bit
    have ho : (3*b-2*z-1)%2=j := by
      rw [show 3*b-2*z-1=b-1+2*(b-z) by ring,Int.add_mul_emod_self_left]
      omega
    have h₂ := (hb (3*b-2*z-1) (by omega)).mpr ho
    rw [Fast,sub_add_cancel] at h₂
    obtain ⟨D,hD,v⟩ := ha (2*b-z) (by omega)
    refine ⟨by omega,?_,h.rebound h₁ (v.leave (by omega) (by omega) (by omega) hx h₂)⟩
    change jump ∣ z-a
    rcases he with rfl|rfl
    · exact hs
    rw [show u-jump-a=u-a-jump by omega]
    exact dvd_sub hs (dvd_refl _)
  obtain ⟨D,_,w⟩ := ha (2*b-u) (by omega)
  rcases w.choose with hx|hx
  · exact ⟨_,hw u (.inl rfl) hx⟩
  exact ⟨_,hw (u-jump) (.inr rfl) (by rwa [show 2*b-(u-jump)=2*b-u+jump by omega])⟩

end Erdos195.Shoal

import Erdos195.Localize

/-!
# Avoiding ordered four-term progressions from a whole half-line

There is a single permutation, with any given power prefix, in which
every remaining four increases through zero. Even the union of the
magnitudes of all starts, ends and steps has lower density zero.
-/

namespace Erdos195

def StartsFour (p : Ranking) (a : ℤ) : Prop :=
  ∃ b, p a < p b ∧ p b < p (2*b-a) ∧ p (2*b-a) < p (3*b-2*a)

def Shadow (p : Ranking) := {m : ℕ | ∃ a b : ℤ,
  p a < p b ∧ p b < p (2*b-a) ∧ p (2*b-a) < p (3*b-2*a) ∧
  (m = a.natAbs ∨ m = (b-a).natAbs ∨ m = (3*b-2*a).natAbs)}

/-- In each occurrence, three quantities must lie in one common band.
The growth condition is additional to the user-specified gaps. -/
structure RayBands (p : Ranking) (T : ℕ) (g L U : ℕ → ℕ) : Prop where
  large : ∀ i, T+i < L i
  width : ∀ i, L i ≤ U i
  gap : ∀ i, U i + g (U i) < L (i+1)
  growth : ∀ i, (i+1)*U i < L (i+1)
  locate : ∀ a b, p a < p b → p b < p (2*b-a) → p (2*b-a) < p (3*b-2*a) →
    a < 0 ∧ 0 ≤ 2*b-a ∧ ∃ i,
      4*(L i:ℤ) < -a ∧ -a ≤ U i ∧
      2*(L i:ℤ) < b-a ∧ b-a ≤ U i ∧
      (L i:ℤ) < 3*b-2*a ∧ 3*b-2*a ≤ U i

open Ray in
theorem half_line_bands (n T : ℕ) (g : ℕ → ℕ) :
    ∃ (f : ℕ ≃ ℤ) (L U : ℕ → ℕ), (∀ i, i < n → f i = 2^i-1) ∧
      RayBands f.symm T g L U := by
  obtain ⟨c,hs⟩ := chain_exists n T g
  obtain ⟨f,hp,hf⟩ := c.enumerate hs
  refine ⟨f,c.L,c.U,hp,c.large,c.width,c.gap,?_,?_⟩
  · intro i
    unfold Chain.L Chain.U lower
    omega
  · intro a b h₁ h₂ h₃
    exact c.locate hs (hf _ _ h₁) (hf _ _ h₂) (hf _ _ h₃)

namespace RayBands

variable {p : Ranking} {T : ℕ} {g L U : ℕ → ℕ} (h : RayBands p T g L U)

include h

theorem protect (a b) (h₁ : p a < p b) (h₂ : p b < p (2*b-a))
    (h₃ : p (2*b-a) < p (3*b-2*a)) : a < -(T:ℤ) ∧ 0 ≤ 2*b-a := by
  obtain ⟨_,hc,i,hl,_⟩ := h.locate _ _ h₁ h₂ h₃
  have := h.large i
  exact ⟨by omega,hc⟩

theorem shadow {m : ℕ} (hm : m ∈ Shadow p) : ∃ i, L i < m ∧ m ≤ U i := by
  obtain ⟨a,b,h₁,h₂,h₃,hm⟩ := hm
  obtain ⟨_,_,i,hw⟩ := h.locate _ _ h₁ h₂ h₃
  exact ⟨i,by omega⟩

theorem initial {i m : ℕ} (hm : m ∈ Shadow p) (hr : m ≤ L (i+1)) : m ≤ U i := by
  obtain ⟨j,hl,hu⟩ := h.shadow hm
  have hL : StrictMono L := strictMono_nat_of_lt_succ (fun j => by
    have := h.gap j
    have := h.width j
    omega)
  have hU : StrictMono U := strictMono_nat_of_lt_succ (fun j => by
    have := h.gap j
    have := h.width (j+1)
    omega)
  exact hu.trans (hU.monotone (Nat.le_of_lt_succ (hL.lt_iff_lt.mp (hl.trans_le hr))))

theorem sparse (D N : ℕ) : ∃ R : ℕ, N < R ∧
    D * {m : ℕ | m ≤ R ∧ m ∈ Shadow p}.ncard ≤ R ∧
    D * {a : ℤ | -(R:ℤ) ≤ a ∧ a < 0 ∧ StartsFour p a}.ncard ≤ R := by
  let i := 2*D+N
  let R := L (i+1)
  have hl := h.large (i+1)
  have hd : D*(U i + 1) ≤ R := by
    have h₁ : 1 ≤ U i := by have := h.large i; have := h.width i; omega
    have h₂ := Nat.mul_le_mul_right (U i) (show 2*D ≤ i+1 by unfold i; omega)
    rw [mul_assoc] at h₂
    have h₃ := h.growth i
    have h₄ := Nat.le_mul_of_pos_right D h₁
    unfold R
    rw [mul_add,mul_one]
    omega
  have hs : {m : ℕ | m ≤ R ∧ m ∈ Shadow p} ⊆ ↑(Finset.range (U i + 1)) :=
    fun m hm => Finset.mem_range.mpr (Nat.lt_succ_of_le (h.initial hm.2 hm.1))
  have ht := Set.ncard_le_ncard hs (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset,Finset.card_range] at ht
  refine ⟨R,by unfold R; unfold i at *; omega,(Nat.mul_le_mul_left D ht).trans hd,?_⟩
  let neg (x : ℕ) := -(x:ℤ)
  have hs' : {a : ℤ | -(R:ℤ) ≤ a ∧ a < 0 ∧ StartsFour p a} ⊆
      neg '' (Finset.range (U i + 1) : Set ℕ) := by
    rintro a ⟨hr,ha,b,h₁,h₂,h₃⟩
    have hm : a.natAbs ∈ Shadow p := ⟨a,b,h₁,h₂,h₃,.inl rfl⟩
    exact ⟨a.natAbs, Finset.mem_range.mpr (Nat.lt_succ_of_le (h.initial (i := i) hm
      (by unfold R at hr; omega))),by unfold neg; omega⟩
  have hf := (Finset.range (U i+1)).finite_toSet
  have ht' := (Set.ncard_le_ncard hs' (hf.image neg)).trans (Set.ncard_image_le hf)
  rw [Set.ncard_coe_finset,Finset.card_range] at ht'
  exact (Nat.mul_le_mul_left D ht').trans hd

theorem far (N : ℕ) : ∃ a : ℤ, a < -(N:ℤ) ∧ ¬ StartsFour p a := by
  have := h.large (N+1)
  refine ⟨-(L (N+1):ℤ),by omega,?_⟩
  rintro ⟨b,h₁,h₂,h₃⟩
  have he : L (N+1) ∈ Shadow p := ⟨_,b,h₁,h₂,h₃,.inl (by simp)⟩
  have := h.initial he (le_refl _)
  have := h.gap N
  omega

end RayBands

/-- The order of quantifiers matters: this is one permutation for
all density denominators, not a family depending on D. -/
theorem half_line_dense (n T : ℕ) :
    ∃ f : ℕ ≃ ℤ, (∀ i, i < n → f i = 2^i-1) ∧
      (∀ a b, f.symm a < f.symm b → f.symm b < f.symm (2*b-a) →
        f.symm (2*b-a) < f.symm (3*b-2*a) → a < -(T:ℤ) ∧ 0 ≤ 2*b-a) ∧
      (∀ D N : ℕ, ∃ R : ℕ, N < R ∧
        D * {m : ℕ | m ≤ R ∧ m ∈ Shadow f.symm}.ncard ≤ R ∧
        D * {a : ℤ | -(R:ℤ) ≤ a ∧ a < 0 ∧ StartsFour f.symm a}.ncard ≤ R) ∧
      (∀ N : ℕ, ∃ a : ℤ, a < -(N:ℤ) ∧ ¬ StartsFour f.symm a) := by
  obtain ⟨f,_,_,hp,h⟩ := half_line_bands n T (fun _ => 0)
  exact ⟨f,hp,h.protect,h.sparse,h.far⟩

/-- In particular, bounded-below sets of starts can be protected with
the same initial word as in the finite-start problem. -/
theorem half_line (n T : ℕ) :
    ∃ f : ℕ ≃ ℤ, (∀ i, i < n → f i = 2^i-1) ∧
      ∀ a : ℤ, -(T:ℤ) ≤ a → ¬StartsFour f.symm a := by
  obtain ⟨f,hp,h,_⟩ := half_line_dense n T
  refine ⟨f,hp,?_⟩
  rintro a ha ⟨b,h₁,h₂,h₃⟩
  exact (h a b h₁ h₂ h₃).1.not_ge ha

end Erdos195

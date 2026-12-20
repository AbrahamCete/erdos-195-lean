import Erdos195.CornerMesh

/-!
# Quadratic supersaturation with deletion

Each mesh and residue is charged either to a deleted vertex in that
residue or to an actual surviving inward triple and its step quotient.
-/

namespace Erdos195.Corner

open Direction

noncomputable def survivors (R : RelationZ) (t r m : ℤ) (D : Finset ℤ) : Finset (ℤ × ℤ) := by
  classical
  exact ((Finset.Icc t (2*t+r)).product (Finset.Icc m (t+r))).filter fun p =>
    Inward R t r p.1 p.2 ∧ p.1 ∉ D ∧ p.1+p.2 ∉ D ∧ p.1+2*p.2 ∉ D

namespace Stage

variable {R : RelationZ} {t l r : ℤ} {m N : ℕ} {D : Finset ℤ} {S : Finset (ℤ × ℤ)}

private abbrev Charge (m N : ℕ) (D : Finset ℤ) (S : Finset (ℤ × ℤ)) :=
  (Fin m × D) ⊕ (Fin (N+10) × S)

private def Assigned (u : Fin m × Fin m) : Charge m N D S → Prop
  | .inl (i,z) => i = u.1 ∧ z.val%((m:ℤ)+i.val) = u.2.val
  | .inr (d,p) => 0 < (d.val:ℤ) ∧ p.val.2 = ((m:ℤ)+u.1.val)*d.val ∧
      p.val.1%((m:ℤ)+u.1.val) = u.2.val

private theorem unique {u v : Fin m × Fin m} {c : Charge m N D S}
    (hu : Assigned u c) (hv : Assigned v c) : u = v := by
  rcases c with ⟨i,z⟩|⟨d,p⟩
  · obtain ⟨h₁,h₂⟩ := hu
    obtain ⟨h₃,h₄⟩ := hv
    exact Prod.ext (h₁.symm.trans h₃) (Fin.ext (by omega))
  · obtain ⟨hd,h₁,h₂⟩ := hu
    obtain ⟨_,h₃,h₄⟩ := hv
    have := mul_right_cancel₀ hd.ne' (h₁.symm.trans h₃)
    have he : u.1 = v.1 := Fin.ext (by omega)
    rw [he] at h₂
    exact Prod.ext he (Fin.ext (by omega))

private theorem assign (h : Stage R t l r)
    (ht : 2000*buffer*m ≤ t) (hn : t ≤ (N:ℤ)*m)
    (hl : 20*(m:ℤ) ≤ l) (hr : 20*(m:ℤ) ≤ r)
    (u : Fin m × Fin m) (D : Finset ℤ) :
    ∃ c : Charge m N D (survivors R t r m D), Assigned u c := by
  let q : ℤ := m+u.1.val
  have h₀ := u.1.isLt
  have h₁ := u.2.isLt
  have hq : (m:ℤ) ≤ q ∧ q < 2*(m:ℤ) := by unfold q; omega
  have hp : 0 < q := by omega
  have hh := buffer_large
  have hq' := mul_le_mul_of_nonneg_left hq.2.le (show 0 ≤ 1000*buffer by omega)
  rw [show 1000*buffer*(2*(m:ℤ)) = 2000*buffer*m by ring] at hq'
  obtain ⟨a,d,hw,ha,hd,hd'⟩ := h.spray hp (by omega : 0 ≤ (u.2.val:ℤ))
    (by omega) (by omega) (by omega) (by omega)
  have cost : t/q < (N:ℤ)+1 := by
    have := mul_le_mul_of_nonneg_left hq.1 (show 0 ≤ (N:ℤ) by omega)
    rw [Int.ediv_lt_iff_lt_mul hp,add_mul,one_mul]; omega
  by_cases bad : ∃ z ∈ D, z%q = (u.2.val:ℤ)
  · obtain ⟨z,hz,he⟩ := bad
    exact ⟨.inl (u.1,⟨z,hz⟩),rfl,he⟩
  have clean (n : ℤ) : a+q*n ∉ D := fun he =>
    bad ⟨_,he,by rwa [Int.add_mul_emod_self_left]⟩
  have step : q ≤ q*d := le_mul_of_one_le_right hp.le (by omega)
  have hs : (a,q*d) ∈ survivors R t r m D := by
    have hb := hw.1
    have hc := hw.2.2.1
    simp only [survivors,Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ?_,hw,by simpa using clean 0,
      clean d,by rw [show a+2*(q*d) = a+q*(2*d) by ring]; exact clean _⟩
    exact ⟨Finset.mem_Icc.mpr ⟨hb,by dsimp; omega⟩,Finset.mem_Icc.mpr
      ⟨by dsimp; omega,by dsimp; omega⟩⟩
  refine ⟨.inr (⟨d.toNat,by omega⟩,⟨(a,q*d),hs⟩),?_⟩
  change 0 < (d.toNat:ℤ) ∧ q*d = q*(d.toNat:ℤ) ∧ a%q = _
  rw [Int.toNat_of_nonneg hd.le]
  exact ⟨hd,rfl,ha⟩

/-- In particular, if N is fixed and at most half of m points are
deleted, there remain at least m²/(2(N+10)) inward triples of step ≥ m. -/
theorem mass (h : Stage R t l r)
    (ht : 2000*buffer*m ≤ t) (hn : t ≤ (N:ℤ)*m)
    (hl : 20*(m:ℤ) ≤ l) (hr : 20*(m:ℤ) ≤ r) (D : Finset ℤ) :
    m*m ≤ m*D.card + (N+10)*(survivors R t r m D).card := by
  classical
  choose f hf using fun u : Fin m × Fin m => assign h ht hn hl hr u D
  have hi : Function.Injective f := by
    intro u v he
    exact unique (hf u) (by rw [he]; exact hf v)
  simpa only [Charge,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
    using Fintype.card_le_of_injective f hi

end Stage
end Erdos195.Corner

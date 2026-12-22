import Erdos195.SparNest

/-! # A finite obstruction for completely unrestricted pairs of orders -/

namespace Erdos195.Spar
open Erdos195.Keel Erdos195.Mast Erdos195.Boom

variable {K M H : ℕ} {r : ℕ → ℕ → Prop}

def Break (K H : ℕ) (r : ℕ → ℕ → Prop) :=
  ∃ x y : ℕ, Wide K x y ∧ y ≤ H ∧ r y x

theorem safe (h : Track r) (b : ¬ Break K H r) : Safe K H r := by
  intro x y g p
  have := g.2.1
  exact (h.total (by omega)).resolve_right (fun e => b ⟨x,y,g,p,e⟩)

theorem Sorted.relax (g : Sorted K H r) (e : K ≤ M) : Sorted M H r :=
  fun p l h => g p ((Nat.mul_le_mul_right _ e).trans l) h

/-- Either internal order misses the uniform sign just above 3, or
there is a nested forbidden rectangle. The separation parameter M and
the opening K are independent. This assumes neither internal cleanliness
nor finite predecessor sets. -/
theorem duel (K M : ℕ) :
    ∃ H : ℕ, 0 < H ∧ ∀ {r s : ℕ → ℕ → Prop}, Track r → Track s →
      Break K H r ∨ Break K H s ∨ ∃ x y u v : ℕ, Nest M H r s x y u v := by
  obtain ⟨R,p,w⟩ := radial K
  obtain ⟨V,hv,b⟩ := nested (R+M) (by omega)
  obtain ⟨D,hd,v⟩ := w V
  refine ⟨V*D,Nat.mul_pos hv hd,?_⟩
  intro r s h g
  by_cases a : Break K (V*D) r
  · exact Or.inl a
  by_cases c : Break K (V*D) s
  · exact Or.inr (Or.inl c)
  have f : Safe K (V*D) r := safe h a
  have j : Safe K (V*D) s := safe g c
  obtain ⟨x,y,l,u,n⟩ := b (scale_order h hd) (scale_order g hd)
    (f.zoom hd le_rfl (by omega)) (j.zoom hd le_rfl (by omega))
    (Sorted.relax (v h f) (by omega)) (Sorted.relax (v g j) (by omega))
  exact Or.inr (Or.inr ⟨_,_,_,_,n.map hd le_rfl (by omega)⟩)

end Erdos195.Spar

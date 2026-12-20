import Erdos195.ArmGrid

/-!
# Quadratic inversion count with deletion

Each inversion receives at most six charges. A deleted point receives
at most twelve charges per grid row. No distribution hypothesis on
deleted points or on the ambient time order is used.
-/

namespace Erdos195.Arm

noncomputable def survivors (R : RelationZ) (t j k : ℤ)
    (D : Finset ℤ) : Finset (ℤ × ℤ) := by
  classical
  exact ((Finset.Icc t (3*t)).product (Finset.Icc t (3*t))).filter fun p =>
    Flip R t j k p.1 p.2 ∧ p.1 ∉ D ∧ p.2 ∉ D

namespace Frame

private abbrev Charge (n : ℕ) (D : Finset ℤ) (S : Finset (ℤ × ℤ)) :=
  (Fin 6 × Fin 2 × Fin (n+1) × D) ⊕ (Fin 6 × S)

variable {R : RelationZ} {t b j : ℤ} {n : ℕ} {D : Finset ℤ} {S : Finset (ℤ × ℤ)}

private def Assigned (t j : ℤ) (u : Fin (n+1) × Fin (n+1)) : Charge n D S → Prop
  | .inl (a,s,i,z) => i = u.1 ∧
      (if s = 0 then (grid t j i u.2 a).1 else (grid t j i u.2 a).2) = z.val
  | .inr (a,p) => grid t j u.1 u.2 a = p.val

private theorem unique {u v : Fin (n+1) × Fin (n+1)} {c : Charge n D S}
    (hu : Assigned t j u c) (hv : Assigned t j v c) : u = v := by
  rcases c with ⟨a,s,i,z⟩|⟨a,p⟩
  · obtain ⟨e,he⟩ := hu
    obtain ⟨e',he'⟩ := hv
    have eq : (u.2.val : ℤ) = v.2.val := by
      apply grid_column (t := t) (j := j) (i := i) (a := a)
      by_cases h : s = 0
      · simp only [h,↓reduceIte] at he he'
        exact .inl (he.trans he'.symm)
      · simp only [h,↓reduceIte] at he he'
        exact .inr (he.trans he'.symm)
    exact Prod.ext (e.symm.trans e') (Fin.ext (by omega))
  · have eq : grid t j u.1 u.2 a = p.val := hu
    have eq' : grid t j v.1 v.2 a = p.val := hv
    obtain ⟨h₁,h₂⟩ := grid_unique (eq.trans eq'.symm)
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem assign (f : Frame R t b) (hj : 0 ≤ j) (hj' : j ≤ 1)
    (ht : 180*((n:ℤ)+1) ≤ t) (hb : threshold t j+8*n ≤ b)
    (D : Finset ℤ) (u : Fin (n+1) × Fin (n+1)) :
    ∃ c : Charge n D (survivors R t j n D), Assigned t j u c := by
  obtain ⟨a,ha⟩ := f.grid_flip (i := u.1) (h := u.2) hj hj' ht hb
    (by omega) (by omega) (by omega) (by omega)
  let p := grid t j u.1 u.2 a
  by_cases hx : p.1 ∈ D
  · exact ⟨.inl (a,0,u.1,⟨p.1,hx⟩),rfl,rfl⟩
  by_cases hy : p.2 ∈ D
  · exact ⟨.inl (a,1,u.1,⟨p.2,hy⟩),rfl,rfl⟩
  have hp : p ∈ survivors R t j n D := by
    change Flip R t j n p.1 p.2 at ha
    simp only [survivors,Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩, Finset.mem_Icc.mpr ⟨?_,?_⟩⟩,ha,hx,hy⟩
    all_goals obtain ⟨hl,hm,hu,_⟩ := ha; omega
  exact ⟨.inr (a,⟨p,hp⟩),rfl⟩

theorem mass (f : Frame R t b) (hj : 0 ≤ j) (hj' : j ≤ 1)
    (ht : 180*((n:ℤ)+1) ≤ t) (hb : threshold t j+8*n ≤ b) (D : Finset ℤ) :
    (n+1)*(n+1) ≤ 12*(n+1)*D.card + 6*(survivors R t j n D).card := by
  classical
  choose g hg using fun u : Fin (n+1) × Fin (n+1) => f.assign hj hj' ht hb D u
  have hi : Function.Injective g := fun u v e => unique (hg u) (by rw [e]; exact hg v)
  have hc := Fintype.card_le_of_injective g hi
  simp only [Charge,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at hc
  rw [show 12*(n+1)*D.card = 6*(2*((n+1)*D.card)) by ring]
  exact hc

end Frame
end Erdos195.Arm

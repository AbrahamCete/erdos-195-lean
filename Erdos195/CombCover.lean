import Erdos195.CombRim
import Erdos195.CombCross

/-!
# Every finite history supplies a complete interlaced test
-/

namespace Erdos195.Comb

variable {E : ℕ → Prop} {R m x : ℕ}

theorem Rim.left (h : Rim E R) (e : E x) (r : (2*x+2)%3 = m%3)
    (lo : x+81 ≤ 4*R)
    (c : ∀ z, E z → (2*z+2)%3 = m%3 → gap R z ≤ gap R x) :
    ∃ f t, Hook E (fun z => ¬ E z) (8*R) m f t := by
  let k := (4*R-x+80)/81
  have w : 0 < k ∧ 4*R ≤ x+81*k ∧ x+81*k ≤ 4*R+80 ∧
      81*k ≤ 2*(4*R-x) := by
    unfold k
    omega
  have b := h.box x e
  have a := h.core (x+81*k) (by omega) (by omega)
  have miss : ∀ z, (2*z+2)%3 = m%3 → z < x ∨ 8*R < z+x → ¬ E z := by
    intro z rz l ez
    have v := c z ez rz
    unfold gap at v
    omega
  by_cases u : E (x+108*k)
  · by_cases v : E (x+144*k)
    · refine ⟨x-48*k,48*k,by omega,by omega,miss _ (by omega) (by omega),?_,?_,
        miss _ (by omega) (by omega),by omega⟩
      · rwa [show x-48*k+48*k = x by omega]
      · rwa [show x-48*k+4*(48*k) = x+144*k by omega]
    refine ⟨x-36*k,36*k,by omega,by omega,miss _ (by omega) (by omega),?_,?_,?_,by omega⟩
    · rwa [show x-36*k+36*k = x by omega]
    · rwa [show x-36*k+4*(36*k) = x+108*k by omega]
    · rwa [show x-36*k+5*(36*k) = x+144*k by omega]
  refine ⟨x-27*k,27*k,by omega,by omega,miss _ (by omega) (by omega),?_,?_,?_,by omega⟩
  · rwa [show x-27*k+27*k = x by omega]
  · rwa [show x-27*k+4*(27*k) = x+81*k by omega]
  · rwa [show x-27*k+5*(27*k) = x+108*k by omega]

/-- Every last-site residue is served. At most three patterns need be fixed. -/
theorem Rim.cover (h : Rim E R) : Cover E (fun z => ¬ E z) (8*R) := by
  intro m
  obtain ⟨x,e,r,l,c⟩ := h.edge m
  unfold gap at l
  rcases show x+81 ≤ 4*R ∨ 4*R+81 ≤ x by omega with i|i
  · exact h.left e r i c
  exact h.right e r i c

/-- At most six new anchors suffice, independent of the test ray
and of all spatial scales. -/
theorem Cover.pack {F : ℕ → Prop} (c : Cover E F R) :
    ∃ S : Finset ℕ, S.card ≤ 6 ∧ (∀ f ∈ S, f ≤ R ∧ F f) ∧
      Cover E (· ∈ S) R := by
  choose i j p using c
  let S := ((Finset.range 3).image i) ∪ ((Finset.range 3).image (fun k => i k+5*j k))
  refine ⟨S,?_,?_,?_⟩
  · exact (Finset.card_union_le _ _).trans
      ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (by simp))
  · intro f h
    rcases Finset.mem_union.mp h with u|u
    · obtain ⟨k,_,v⟩ := Finset.mem_image.mp u
      subst f
      have b := (p k).bound
      exact ⟨by omega,(p k).left⟩
    obtain ⟨k,_,v⟩ := Finset.mem_image.mp u
    subst f
    exact ⟨(p k).bound,(p k).right⟩
  intro m
  let k := m % 3
  have t : k ∈ Finset.range 3 := Finset.mem_range.mpr (by unfold k; omega)
  obtain ⟨a,b,_,e,e',_,j'⟩ := p k
  exact ⟨i k, j k, a,b,Finset.mem_union_left _ (Finset.mem_image_of_mem i t),e,e',
    Finset.mem_union_right _ (Finset.mem_image_of_mem (fun k => i k+5*j k) t),
    j'.trans (Nat.mod_mod _ _)⟩

end Erdos195.Comb

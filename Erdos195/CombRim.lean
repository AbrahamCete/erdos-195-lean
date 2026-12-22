import Erdos195.CombHook

/-!
# A straddling hook at every sufficiently populated finite cut

At a spatial extremum in one class modulo three, match the residue
modulo 81 near the centre. If the opposite outside position of a hook
is old, the distance from the extremum increases by 4/3. Three such
increases would exceed the diameter since 64/27 > 2. All positions
stay in the original class modulo three.
-/

namespace Erdos195.Comb

/-- An old set contained in a padded box, with the central 167 sites old. -/
structure Rim (E : ℕ → Prop) (R : ℕ) : Prop where
  size : 83 ≤ R
  box : ∀ x, E x → 3*R ≤ x ∧ x ≤ 5*R
  core : ∀ x, 4*R ≤ x+83 → x ≤ 4*R+83 → E x

def gap (R x : ℕ) := max (x-4*R) (4*R-x)

variable {E : ℕ → Prop} {R m x : ℕ}

theorem Rim.edge (h : Rim E R) (m : ℕ) :
    ∃ x, E x ∧ (2*x+2)%3 = m%3 ∧ 81 ≤ gap R x ∧
      ∀ z, E z → (2*z+2)%3 = m%3 → gap R z ≤ gap R x := by
  classical
  let S := (Finset.range (5*R+1)).filter (fun x => E x ∧ (2*x+2)%3 = m%3)
  let a := 4*R+81
  have b : ∃ y, a ≤ y ∧ y ≤ a+2 ∧ (2*y+2)%3 = m%3 := by
    let i := 2*m+2+2*R
    refine ⟨a+i%3,by omega,by omega,?_⟩
    have eq : 2*(a+i%3)+2+3*(2*(i/3)) = m+3*(4*R+56+m) := by
      unfold a i
      omega
    rw [← Nat.add_mul_mod_self_left (2*(a+i%3)+2) 3 (2*(i/3)), eq, Nat.add_mul_mod_self_left]
  obtain ⟨y,l,u,w⟩ := b
  unfold a at l u
  have i : ∀ z, E z → (2*z+2)%3 = m%3 → z ∈ S := by
    intro z ez rz
    have := h.box z ez
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ez,rz⟩
  have hy := i y (h.core y (by omega) (by omega)) w
  obtain ⟨x,g,c⟩ := Finset.exists_max_image S (gap R) ⟨y,hy⟩
  obtain ⟨_,e,r⟩ := Finset.mem_filter.mp g
  exact ⟨x,e,r,le_trans (show 81 ≤ gap R y by unfold gap; omega) (c y hy),
    fun z ez rz => c z (i z ez rz)⟩

theorem Rim.right (h : Rim E R) (e : E x) (r : (2*x+2)%3 = m%3)
    (lo : 4*R+81 ≤ x)
    (c : ∀ z, E z → (2*z+2)%3 = m%3 → gap R z ≤ gap R x) :
    ∃ f t, Hook E (fun z => ¬ E z) (8*R) m f t := by
  let k := (x-4*R+80)/81
  have w : 0 < k ∧ 4*R ≤ x-81*k+80 ∧ x-81*k ≤ 4*R ∧
      81*k ≤ 2*(x-4*R) := by
    have := h.size
    unfold k
    omega
  have b := h.box x e
  have a := h.core (x-81*k) (by omega) (by omega)
  have miss : ∀ z, (2*z+2)%3 = m%3 → x < z ∨ z+x < 8*R → ¬ E z := by
    intro z rz l ez
    have v := c z ez rz
    unfold gap at v
    omega
  by_cases u : E (x-108*k)
  · by_cases v : E (x-144*k)
    · refine ⟨x-192*k,48*k,by omega,by omega,miss _ (by omega) (by omega),?_,?_,
        miss _ (by omega) (by omega),by omega⟩
      · rwa [show x-192*k+48*k = x-144*k by omega]
      · rwa [show x-192*k+4*(48*k) = x by omega]
    refine ⟨x-144*k,36*k,by omega,by omega,v,?_,?_,miss _ (by omega) (by omega),by omega⟩
    · rwa [show x-144*k+36*k = x-108*k by omega]
    · rwa [show x-144*k+4*(36*k) = x by omega]
  refine ⟨x-108*k,27*k,by omega,by omega,u,?_,?_,miss _ (by omega) (by omega),by omega⟩
  · rwa [show x-108*k+27*k = x-81*k by omega]
  · rwa [show x-108*k+4*(27*k) = x by omega]

end Erdos195.Comb

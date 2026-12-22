import Erdos195.BranchRate

/-! # A comparison budget rules out a recurrent dyadic line

This step knows nothing about the cost of the missing falls. It needs
only a comparison certificate with enough range to reach fixed markers.
-/

namespace Erdos195.Branch
open Flare Surge Tide Beacon

variable {p : Ranking} {M : Budget} {k j : ℕ} {r b x z : ℤ}

theorem no_unit_fall {n : ℕ} {O : ℤ} (w : Run p O n) (ho : O ≤ x) :
    ¬ Desc p x 1 := by
  rintro ⟨hl,hr⟩
  rcases w.either ho with h|h
  · exact h.not_ge hr.le
  · rw [Rise,show x+1+1=x+2*1 by ring] at h
    exact h.not_ge hl.le

theorem Ample.view (h : Ample p M) (he : z=2^j*x+b) (hz : 2*|r| ≤ z)
    (hx : 2*fee M (k+j) ≤ z) :
    ∃ (D : ℤ) (n : ℕ), 3*z ≤ 2^j*D ∧ Access (zoom (zoom p k r) j b) (x-100) n D := by
  have hg := le_mul_of_one_le_left (show 0 ≤ z by have := abs_nonneg r;omega)
    (Grid.step (k := k))
  rw [abs_eq_max_neg] at hz
  have hu : 2^(k+j)*x+(2^k*b+r)=2^k*z+r := by rw [he,pow_add];ring
  obtain ⟨D,n,hd,w⟩ := h (k+j) (2^k*b+r) x (by omega)
  rw [hu,pow_add,mul_assoc] at hd
  refine ⟨D,n,Int.le_of_mul_le_mul_left ?_ (by positivity : (0:ℤ) < 2^k),?_⟩
  · rw [mul_left_comm _ 3];omega
  · rw [show zoom (zoom p k r) j b = zoom p (k+j) (2^k*b+r) by
      funext i;unfold zoom;congr 1;rw [pow_add];ring]
    exact w

theorem fixed_turn {q : Ranking} (hp : Function.Injective q) (h4 : FourFree q) :
    ∃ T : ℤ, ∀ i ≥ T, ∀ (D : ℤ) (n : ℕ), 3*i ≤ D → Access q (i-100) n D →
      ¬ Asc q i 1 ∧ ¬ Desc q i 1 := by
  let S := Finset.Icc (0:ℤ) 102
  obtain ⟨T,ht⟩ := prior hp (S.sup q + 1)
  refine ⟨max 400 (T+56),fun i hi D n hd w => ⟨fun h => ?_,no_unit_fall w.toRun (by omega)⟩⟩
  let a := 100+(i+1)%2
  have hm (b : ℤ) (hl : a-100 ≤ b) (hu : b ≤ a+1) : Marker q (i-100) b i := by
    refine ⟨fun z _ => h4 b z,.inr fun u h₁ _ => ?_⟩
    have hh : q b ≤ S.sup q := Finset.le_sup (f := q)
      (show b ∈ S from Finset.mem_Icc.mpr (by unfold a at *;omega))
    have := ht u (by omega)
    omega
  exact w.ripple (x := a) h (by omega) (by unfold a;omega) (by unfold a;omega)
    (by unfold a;omega) (hm a (by omega) (by omega))
    (hm (a+1) (by omega) le_rfl) (hm (a-100) le_rfl (by omega))

theorem Ample.no_line (h : Ample p M) (hp : Function.Injective p) (h4 : FourFree p)
    (k : ℕ) (r : ℤ) : ¬ Persistent (zoom p k r) := by
  rintro ⟨j,s,e⟩
  obtain ⟨T,ht⟩ := fixed_turn (zoom_inj (zoom_inj hp k r) j s)
    (affine_free (affine_free h4 k r) j s)
  have hc : ∀ L : ℤ, ∃ z ≥ L, z%2^j = s ∧
      (Asc (zoom p k r) z (2^j) ∨ Desc (zoom p k r) z (2^j)) := by
    intro L
    rcases e with e|e
    · obtain ⟨z,hz,he,hg⟩ := e L;exact ⟨z,hz,he,.inl hg⟩
    · obtain ⟨z,hz,he,hg⟩ := e L;exact ⟨z,hz,he,.inr hg⟩
  obtain ⟨z,hz,he,hg⟩ := hc (max (2^j*T+s) (max (2*|r|) (2*fee M (k+j))))
  let i := z/2^j
  have hh := Int.emod_add_mul_ediv z (2^j)
  rw [he] at hh
  have hi : z=2^j*i+s := by unfold i;omega
  have hj : (0:ℤ) < 2^j := by positivity
  obtain ⟨D,n,hd,w⟩ := h.view (r := r) (k := k) hi (by omega) (by omega)
  have hu : 0 ≤ s := by rw [←he];exact Int.emod_nonneg _ hj.ne'
  have ha := ht i (Int.le_of_mul_le_mul_left (by omega) hj) D n
    (Int.le_of_mul_le_mul_left (by linarith) hj) w
  simp only [Asc,Desc,zoom,←hi,show 2^j*(i+1)+s=z+2^j by linarith,
    show 2^j*(i+2*1)+s=z+2*2^j by linarith] at ha
  unfold Asc Desc zoom at hg
  exact hg.elim ha.1 ha.2

end Erdos195.Branch

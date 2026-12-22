import Erdos195.GaleField

/-! # Exact powers of two between consecutive visits of one color -/

namespace Erdos195.Gale
open Erdos195.Span Finset

/-- Two sites of one color with only the opposite color in between. -/
structure Gap (p : Ranking) (T : ℕ) (u v : ℤ) : Prop where
  lt : u < v
  ends : paint p T u = paint p T v
  middle : ∀ i, u < i → i < v → paint p T u ≠ paint p T i

variable {p : Ranking} {T : ℕ} {l r u v a b c d n x : ℤ}

/-- The point nearest to the cut must be the exact midpoint. -/
theorem Field.mid (w : Field p T l r) (ha : Inside l r a) (hb : Inside l r b)
    (g : Gap p T a b) (h : a+1 < b) : ∃ i : ℤ, a+b=2*i := by
  let S := Ioo a b
  have ne : S.Nonempty := ⟨a+1,mem_Ioo.mpr ⟨by omega,h⟩⟩
  obtain ⟨i,hi,f⟩ := S.exists_min_image (penalty p T) ne
  obtain ⟨hi₀,hi₁⟩ := mem_Ioo.mp hi
  have hh := ha.shrink hb hi₀.le hi₁.le
  refine ⟨i,?_⟩
  rcases lt_trichotomy (a+b) (2*i) with e|e|e
  · have hx : 2*i-b ∈ S := mem_Ioo.mpr ⟨by omega,by omega⟩
    exact (not_lt_of_ge (f _ hx) (w.move hb hh (ha.shrink hb (by omega) (by omega))
      (show b+(2*i-b)=2*i by omega) (by rw [←g.ends];exact g.middle _ hi₀ hi₁)
      (by rw [←g.ends];exact g.middle _ (by omega) (by omega)))).elim
  · exact e
  · have hx : 2*i-a ∈ S := mem_Ioo.mpr ⟨by omega,by omega⟩
    exact (not_lt_of_ge (f _ hx) (w.move ha hh (ha.shrink hb (by omega) (by omega))
      (show a+(2*i-a)=2*i by omega) (g.middle _ hi₀ hi₁)
      (g.middle _ (by omega) (by omega)))).elim

theorem Field.dyadic (w : Field p T l r) (ha : Inside l r a) (hb : Inside l r b)
    (g : Gap p T a b) : Dy (b-a) := by
  have pos := g.lt
  obtain ⟨k,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd
    (show (b-a).toNat ≠ 0 by omega)
  have he' : b-a = (2:ℤ)^k*m := by
    have := (show ((b-a).toNat:ℤ) = (2:ℤ)^k*m by exact_mod_cast he)
    omega
  have hm' : 0 < m := by obtain ⟨i,hi⟩ := hm;omega
  by_cases e : m=1
  · exact ⟨k,by rw [he',e];simp⟩
  let d : ℤ := 2^k
  have hd : 0 < d := by unfold d;positivity
  have hb' : a+(m:ℤ)*d=b := by unfold d;rw [mul_comm];omega
  have hw := w.line (x := a) hd.ne' (u := 0) (v := m) (by simpa) (by rwa [hb'])
  have ht : Gap (sub p a d) T 0 (m:ℤ) := by
    refine ⟨by omega,by simpa only [paint.sub,hb',zero_mul,add_zero] using g.ends,?_⟩
    intro i hi hu
    rw [paint.sub,zero_mul,add_zero,paint.sub]
    exact g.middle _ (lt_add_of_pos_right _ (mul_pos hi hd))
      (by rw [←hb'];gcongr)
  obtain ⟨j,hj⟩ := hw.mid (a := 0) (b := m) (by unfold Inside;omega)
    (by unfold Inside;omega) ht (by omega)
  obtain ⟨i,hi⟩ := hm
  omega

theorem Field.beam (w : Field p T l r) (hd : d ≠ 0)
    (hu : Inside l r (x+u*d)) (hv : Inside l r (x+v*d))
    (h : u < v) (he : paint p T (x+u*d) = paint p T (x+v*d))
    (f : ∀ i, u < i → i < v → paint p T (x+u*d) ≠ paint p T (x+i*d)) :
    Dy (v-u) :=
  (w.line hd hu hv).dyadic (by unfold Inside;omega) (by unfold Inside;omega)
    ⟨h,he,f⟩

theorem dy_even (h : Dy d) (hd : 1 < d) : d%2 = 0 := by
  obtain ⟨_|k,e⟩ := h
  · rw [pow_zero] at e;omega
  · rw [pow_succ] at e;omega

end Erdos195.Gale

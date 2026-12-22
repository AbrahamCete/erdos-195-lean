import Erdos195.SurfOdd

/-! # Exact stride valuation, sign, aperture and clock on any lattice -/

namespace Erdos195.Surf
open Erdos195.Span Shoal Beacon Swell Tide Finset

/-- A trace remembers the low bits of any hit after the cutoff.
Thus repeated hits of the same column at the same level never help. -/
def trace (P : Pattern) (J : ℕ) : Stop where
  mark n x := ∃ j, J ≤ j ∧ j ≤ n ∧ ∃ y, P j y ∧ 2^j ∣ y-x
  tile _ := by
    rintro x x' h ⟨j,hj,hk,y,hy,hd⟩
    refine ⟨j,hj,hk,y,hy,?_⟩
    rw [show y-x'=y-x+(x-x') by ring]
    exact dvd_add hd ((pow_dvd_pow _ hk).trans h)
  grow h := fun ⟨j,hj,hk,hy⟩ => ⟨j,hj,hk.trans h,hy⟩

/-- Pool the different signed factors *before* measuring the union. -/
def spread (p : Ranking) (C r d : ℤ) (L N : ℕ) : Pattern := fun j y =>
  ∃ z ∈ keys C, swath p r d z L N j y

variable {b h L i j J N M : ℕ} {E : ℝ} {p : Ranking} {Z : Stop} {x y z C a r d : ℤ}

private theorem loaded (hz : z ∈ keys C) (hd : 0 < d) {A : ℕ}
    (hA : wide L d z ≤ A) (hM : ∀ x : ℤ, M ≤ x.natAbs → N ≤ p x)
    (w : core (fun x => p (r+d*x)) gear z (A+r.natAbs+M+1) j y) :
    swath p r d z L N j y := by
  obtain ⟨hy,hc,hw⟩ := w
  obtain ⟨hs,hx,ht⟩ := normalize_turn (L := A) (r := r) (M := M) gentle hd hy hc
  refine ⟨hs,narrow hd (mem_keys.mp hz).2 (le_trans (by gcongr) hx),hM _ ht,?_⟩
  unfold Desc at *
  ring_nf at hw ⊢
  exact hw

private theorem join (h : swath p (r+d*a) (d*2^i) z L N j y) :
    swath p r d z L N (i+j) (2^i*y+a) := by
  unfold swath
  dsimp only
  rw [show r+d*(2^i*y+a)=(r+d*a)+d*2^i*y by ring,
    show d*(z*2^(i+j))=d*2^i*(z*2^j) by rw [pow_add];ring]
  exact h

theorem Bureau.fills (v : Bureau b h E) (hp : Function.Injective p)
    (h4 : FourFree p) (hd : 0 < d)
    (w : ∀ j ≥ J, ∀ y, spread p (2^(h+100)) r d L N j y → Z.mark j y) :
    Z.size = 1 := by
  classical
  obtain ⟨M,hM⟩ := radius hp N
  apply Stop.full (j := J) (C := 2^(h+100))
  intro i hi a _
  let d' := d*2^i
  let r' := r+d*a
  let A := (keys (2^(h+100))).sup (wide L d')
  have hd' : 0 < d' := by unfold d';positivity
  apply v.density (L := A+r'.natAbs+M+1) (affine_inj hp r' hd'.ne')
    (affine_fourFree h4 r' d')
  intro z hz j y hh
  exact w (i+j) (by omega) _ ⟨z,hz,join (loaded hz hd' (le_sup (f := wide L d') hz) hM hh)⟩

/-- In a uniform finite window of sufficiently many levels after
*any* cutoff, all but an arbitrarily small fraction of low-bit
strings have an initial segment matching an inward triple. -/
theorem Bureau.trace (v : Bureau b h E) (hp : Function.Injective p)
    (h4 : FourFree p) (r d : ℤ) (hd : 0 < d) (L N J : ℕ) :
    (trace (spread p (2^(h+100)) r d L N) J).size = 1 :=
  v.fills hp h4 hd (fun j hj y hy => ⟨j,hj,le_rfl,y,hy,by simp⟩)

end Erdos195.Surf

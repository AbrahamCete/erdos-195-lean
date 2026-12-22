import Erdos195.ReefRelay
import Erdos195.ReefRise

/-! # The entire service required by the descending tree -/

namespace Erdos195.Reef
open Branch Flare Shoal

variable {N : ℕ} {a : Guide N} {v : Beam a} {p : Ranking} {x W : ℤ}

private theorem fund {g : ℤ} (hg : 0 < g) (hu : g ≤ jump) :
    2*g*2^(2*N+100) ≤ wide N := by
  change 2*g*reach N ≤ 2^33*reach N
  unfold jump at hu
  exact mul_le_mul_of_nonneg_right (by omega) (by unfold reach;positivity)

theorem Route.ticket (h : Route a p) (hz : v.z=1) (ht : a.cost v.k v.r ≤ Guide.cap N+3)
    {D : ℤ} (hs : ∀ i ≥ x-100, h.safe v i)
    (hc : ∀ i j, x-100 ≤ i → j-i ≤ D → h.close v i j) : Ticket (v.q p) x D := by
  have hw := wide_big N
  have hw' : 0 < wide N := by omega
  have send (i j g : ℤ) (hi : x-100 ≤ i) (hij : i < j) (hd : j-i ≤ D) (hp : i%2 ≠ j%2)
      (hg : 0 < g) (he : g%2=0) (hu : g ≤ jump)
      (hr : v.q p i < v.q p (i+g)) (hv : v.q p (j-1) < v.q p j) : v.q p i < v.q p j := by
    have hh := hs i hi
    have w := h.band hh hw' le_rfl
    by_cases hy : j-i ≤ reach N*reach N
    · exact w.leaving le_rfl hij hy hp hg he (fund hg hu) hr hv
    unfold jump at hu
    exact (h.entry hz ht hh (hc i j hi hd) (lt_of_not_ge hy) (i+g) (by omega : 1 < 2*g)
      (by omega)).leaving w le_rfl hij hp hg he (by omega) hr hv
  refine ⟨⟨⟨h.band (hs _ le_rfl) (by decide) (by norm_num;omega),v.inj h.inj⟩,?_,?_⟩,?_,?_⟩
  · intro i j g hi hij hd hp hg he hu hr hv
    have hh := hs i hi
    have w := h.band hh hw' le_rfl
    by_cases hy : j-i ≤ reach N*reach N
    · exact w.arriving le_rfl hij hy hp hg he (fund hg (by unfold jump;omega)) hr hv
    exact (h.entry hz ht hh (hc i j hi hd) (lt_of_not_ge hy) (j-g) (by omega : 1 < 2*g)
      (by omega)).arriving w le_rfl hij hp hg he (by omega) hr hv
  · intro i j g hi hij hd hp hg he hu
    exact send i j g hi hij hd hp hg he (by unfold jump;omega)
  · have w := h.band (hs x (by omega)) hw' le_rfl
    have hh := (w.patch x le_rfl).either (a := x) (by omega) (by decide : 0 < jump)
      (by unfold jump;omega)
    rwa [show x+2*jump=x+jump+jump by ring] at hh
  intro j hij hd hp
  exact send x j jump (by omega) hij hd hp (by decide) (by decide) le_rfl

theorem ticket (h : Quiet p a W) (hz : v.z=1) (ht : a.cost v.k v.r ≤ Guide.cap N+3)
    {D : ℤ} (hs : ∀ i ≥ x-100, v.Safe W i)
    (hc : ∀ i j, x-100 ≤ i → j-i ≤ D → v.Close i j) : Ticket (v.q p) x D :=
  h.route.ticket hz ht hs hc

end Erdos195.Reef

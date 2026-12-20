import Erdos195.Recovery

/-!
# Large complete rectangles in both directions at one dyadic node

There is no bound on the number, order or sizes of the outliers in a cut.
Each rectangle occupies a single radial direction: the two groups are
separated by more than a factor of two, in the original coordinates.
-/

namespace Erdos195

namespace Torrent

def Rectangle (p : Ranking) (n k : ℕ) (m : ℤ → ℕ) (j : ℤ) :=
  ∃ out, Box k (fun x y => y%2 = j ∧ Gap m out x y ∧ Exposed p n x y)

def Clash (p : Ranking) (n k : ℕ) :=
  ∃ d r, ∀ j : ℤ, 0 ≤ j → j < 2 →
    Rectangle (zoom p d r) n k (zoom Int.natAbs d r) j

theorem absent {p : Ranking} {n k : ℕ} (h : ¬ Clash p n k) : Rule p n k Int.natAbs := by
  intro d r
  have hh : ¬ ∀ j : ℤ, 0 ≤ j → j < 2 →
      Rectangle (zoom p d r) n k (zoom Int.natAbs d r) j := fun hh => h ⟨d,r,hh⟩
  push Not at hh
  obtain ⟨j,hj,hj',hn⟩ := hh
  refine ⟨1-j,by omega,by omega,?_⟩
  rintro out ⟨A,B,hA,hB,he⟩
  apply hn
  refine ⟨out,A,B,hA,hB,?_⟩
  intro x hx y hy
  obtain ⟨hy,hg,hw⟩ := he x hx y hy
  exact ⟨by omega,hg,hw⟩

private theorem pool (N : ℕ) (u : ℕ → ℤ) (hu : Function.Injective u)
    {Q : ℤ → Prop} (hq : ∀ i < N, Q (u i)) : Many N Q := by
  refine ⟨(Finset.range N).image u,by rw [Finset.card_image_of_injective _ hu,
    Finset.card_range],?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  exact hq i (Finset.mem_range.mp hi)

end Torrent

open Torrent

variable {p : Ranking} {n k t T H : ℕ}

/-- An explicit finite test forcing completely exposed k by k rectangles. -/
theorem finite_rectangles (hp : Function.Injective p) (hc : Closed p n)
    (hnet : ∀ r : ℤ, Many (65536*quota k)
      (fun x => (p x < t ∧ x.natAbs ≤ T) ∧ x%32 = r%32))
    (hH : 3*T < H) (ht : ∀ x : ℤ, H ≤ x.natAbs → t ≤ p x)
    (hr : ∀ r : ℤ, Many (1024*quota k)
      (fun x => (p x < n ∧ H ≤ x.natAbs) ∧ x%4 = r%4)) : Clash p n k := by
  by_contra hn
  let v : Scene := ⟨p,n,k,Int.natAbs,hp,hc,absent hn,by intro a b; omega,by intro a b; omega⟩
  have he : v.Late t H := by
    intro h
    obtain ⟨x,hx,hx'⟩ := h.sample (Nat.succ_pos _)
    exact hx'.not_ge (ht _ hx)
  obtain ⟨_,_,_,_,E⟩ := v.start (t := t) (T := T) hnet hr hH he
  exact Scene.impossible E

/-- At every sufficiently late closed cut there is a dyadic class with
both orientations of large Cartesian families of exposed pairs. Each
whole rectangle points either radially outward or radially inward. -/
theorem exposed_rectangles (hp : Function.Injective p) (k : ℕ) :
    ∃ N, ∀ n ≥ N, Closed p n → Clash p n k := by
  let T := 32*(65536*quota k)
  obtain ⟨t,ht⟩ := horizon p T
  obtain ⟨B,hB⟩ := radius hp t
  let H := 3*T+B+1
  obtain ⟨N,hN⟩ := horizon p (4*(H+1024*quota k))
  refine ⟨N,?_⟩
  intro n hn hc
  apply finite_rectangles hp hc (T := T) (H := H) (t := t) ?_ (by unfold H; omega)
    (fun x hx => hB x (by unfold H at hx; omega))
  · intro r
    apply pool _ (fun i => r%4+4*(H+(i:ℤ))) (by intro x y he; dsimp at he; omega)
    intro i hi
    have := hN (r%4+4*(H+(i:ℤ))) (by omega)
    exact ⟨⟨this.trans_le hn,by omega⟩,by omega⟩
  · intro r
    apply pool _ (fun i => r%32+32*(i:ℤ)) (by intro x y he; dsimp at he; omega)
    intro i hi
    have hx : (r%32+32*(i:ℤ)).natAbs ≤ T := by unfold T; omega
    exact ⟨⟨ht _ hx,hx⟩,by omega⟩

end Erdos195

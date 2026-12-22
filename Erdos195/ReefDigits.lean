import Erdos195.ReefRule

/-! # Prescribing every digit after the free pair -/

namespace Erdos195.Reef

namespace Rule

/-- The rule sees all previous bits and both of the free low bits of
the new block. Its output is reduced modulo `2^(N-2)` automatically. -/
def digits {N : ℕ} (hN : 2 ≤ N) (f : ℕ → ℤ → ℤ) : Rule N where
  size := hN
  good i x :=
    let m := (2:ℤ)^(N*i+2)
    (2:ℤ)^(N*(i+1)) ∣ x-(x%m + m*f i (x%m))
  localize := by
    intro i x y h
    have hh : (2:ℤ)^(N*i+2) ∣ x-y :=
      (pow_dvd_pow _ (show N*i+2 ≤ N*(i+1) by rw [Nat.mul_succ];omega)).trans h
    have he := Int.modEq_iff_dvd.mpr hh
    change y%2^(N*i+2)=x%2^(N*i+2) at he
    dsimp
    rw [he]
    exact ⟨fun hx => by convert dvd_sub hx h using 1;ring,
           fun hy => by convert dvd_add hy h using 1;ring⟩
  complete := by
    intro i r
    let m := (2:ℤ)^(N*i+2)
    let z := f i (r%m)-r/m
    refine ⟨z,?_⟩
    change (2:ℤ)^(N*(i+1)) ∣ r+m*z-((r+m*z)%m+m*f i ((r+m*z)%m))
    rw [Int.add_mul_emod_self_left]
    have := Int.emod_add_mul_ediv r m
    unfold z
    rw [mul_sub,show r+(m*f i (r%m)-m*(r/m))-(r%m+m*f i (r%m))=0 by omega]
    exact dvd_zero _

variable {N : ℕ} (a : Rule N)

theorem low {j : ℕ} {y : ℤ} (h : a.guide.cost j y ≤ credit N) :
    N*a.misses (j/N) y ≤ 15*N+268 ∧ a.misses (j/N) y ≤ 149 := by
  change N*a.misses (j/N) y+j%N ≤ credit N at h
  unfold credit allowance Guide.cap at h
  refine ⟨by omega,le_of_not_gt fun hu => ?_⟩
  have := Nat.mul_le_mul_left N (show 150 ≤ a.misses (j/N) y from hu)
  have := a.size
  omega

end Rule

/-- The same signed factor works for every time cut and every
minimum step valuation. No independence of the block rules is needed. -/
theorem reef {N : ℕ} (a : Rule N) {p : Ranking} (hp : Function.Injective p)
    (h4 : FourFree p) (r d : ℤ) (hd : 0 < d) :
    ∃ z, |z| ≤ alphabet N ∧ z%2=1 ∧ ∀ J T : ℕ, ∃ j y, J ≤ j ∧
      N*a.misses (j/N) y ≤ 15*N+268 ∧ a.misses (j/N) y ≤ 149 ∧ Hit p N r d z T j y := by
  obtain ⟨z,hz,ho,h⟩ := fixed a.guide hp h4 r d hd
  refine ⟨z,hz,ho,fun J T => ?_⟩
  obtain ⟨j,y,hj,hc,hw⟩ := h J T
  have := a.low hc
  exact ⟨j,y,hj,this.1,this.2,hw⟩

end Erdos195.Reef

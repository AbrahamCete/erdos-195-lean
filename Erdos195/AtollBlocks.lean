import Erdos195.AtollScript

/-! # Turning a digit script into a flexible guide -/

namespace Erdos195.Atoll
open Reef

namespace Script
variable {N : ℕ} (s : Script)

theorem complete (hN : 6 ≤ N) (i : ℕ) (r : ℤ) :
    ∃ z, ∀ b : ℕ, N*i+6 ≤ b → b < N*(i+1) → s.ok b (r+2^(N*i+6)*z) := by
  obtain ⟨y,⟨z,hz⟩,hh⟩ := s.fill (N*i+6) (N-6) r
  refine ⟨z,fun b hb hl => ?_⟩
  rw [←hz,show r+(y-r)=y by ring]
  exact hh b hb (by rw [Nat.mul_succ] at hl;omega)

def blocks (hN : 6 ≤ N) : Rule N where
  size := by omega
  good i r := ∀ b : ℕ, N*i+6 ≤ b → b < N*(i+1) → s.ok b r
  localize := by
    intro i x y h
    exact ⟨fun h₁ b hb hu => (s.localize ((pow_dvd_pow _ hu).trans h)).mp (h₁ b hb hu),
      fun h₁ b hb hu => (s.localize ((pow_dvd_pow _ hu).trans h)).mpr (h₁ b hb hu)⟩
  complete := by
    intro i r
    obtain ⟨z,hz⟩ := s.complete hN i r
    exact ⟨2^4*z,by rw [show 2^(N*i+2)*(2^4*z)=2^(N*i+6)*z by rw [pow_add,pow_add];ring]
                    exact hz⟩

theorem flexible (hN : 6 ≤ N) : Flexible (s.blocks hN).guide := by
  refine ⟨hN,?_⟩
  rintro _ r ⟨i,rfl⟩
  obtain ⟨z,hz⟩ := s.complete hN i r
  let a := s.blocks hN
  let x := r+2^(N*i+6)*z
  have he : (2:ℤ)^(N*i) ∣ x-r := ⟨2^6*z,by unfold x;rw [pow_add];ring⟩
  refine ⟨z,?_⟩
  change a.cost (N*i+N) x ≤ a.cost (N*i) r
  rw [←Nat.mul_succ,a.atBlock,a.atBlock,(a.count i x).2 hz,a.same he]

theorem limit {hN : 6 ≤ N} {j : ℕ} {y : ℤ}
    (h : (s.blocks hN).guide.cost j y ≤ credit N) :
    (s.blocks hN).misses (j/N) y ≤ 414 := by
  change N*(s.blocks hN).misses (j/N) y+j%N ≤ credit N at h
  unfold credit allowance Guide.cap at h
  by_contra! hh
  have := Nat.mul_le_mul_left N (show 415 ≤ (s.blocks hN).misses (j/N) y from hh)
  omega

end Script

end Erdos195.Atoll

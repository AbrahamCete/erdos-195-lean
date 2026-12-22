import Erdos195.TackPick

/-! # The two complementary gates for one pair of samples -/

namespace Erdos195.Tack
open Erdos195.Span

/-- On the left move a lane from the first to the second of two blocks
of size `2*l`. On the right twice this displacement moves a lane out of
a block of size `l`. No common preference between the two rows is used. -/
structure Plan (u v l b d : ℤ) : Prop where
  y₀ : Gate (-u) (2048-4*l) (2*l) (2*d)
  y₁ : Gate (-u) (2048-2*l) (2*l) (2*d)
  y₂ : Gate (-u) 2048 2048 2
  y₃ : Gate (-u) 1024 1024 4
  y₄ : Cap (2048-4*l) (4*l) d
  y₅ : Cap 2048 (4*l) d
  z₀ : Gate v b l (4*d)
  z₁ : Gate v (b+l) l (4*d)
  z₂ : Gate v 2048 2048 2
  z₃ : Cap b (2*l) (2*d)
  x : Gate (-2*u-v) 2048 2048 2
  a : Gate (-3*u-2*v) 1024 1024 4
  near₁ : 2048-4*l+3 ≤ 2048-u
  near₂ : 2048-u+3 ≤ 2048-2*l
  far₁ : b+3 ≤ 2048+v
  far₂ : 2048+v+3 ≤ b+l
  reach : 2048-2*l+(v+u)+8 ≤ b+l
  ul : 16 ≤ u
  uh : u ≤ 300
  vl : 16 ≤ v

local macro "fit_cap" : tactic => `(tactic|
  (refine ⟨by decide,by decide,by decide,?_,by decide,by decide⟩
   first | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | exact ⟨4,rfl⟩ |
     exact ⟨5,rfl⟩ | exact ⟨6,rfl⟩ | exact ⟨7,rfl⟩))

local macro "fit_test" : tactic => `(tactic|
  (constructor <;> first | decide | fit_cap | (refine ⟨?_,by decide,by decide,by decide,by decide⟩;fit_cap)))

theorem left : Plan 264 72 128 2048 8 := by fit_test
theorem right : Plan 72 264 32 2304 32 := by fit_test

end Erdos195.Tack

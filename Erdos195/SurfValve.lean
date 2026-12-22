import Erdos195.SurfGate

/-! # The existing local long-chord service supplies one eight-way split -/

namespace Erdos195.Surf
open Erdos195.Span Rill Flare Swell

variable {p : Ranking} {m r q M : ℤ}

private theorem rules (w : Purse p M) (hq : Dy q) (hb : q ≤ 4) (hr : 0 ≤ r)
    (hu : m ≤ 2*M) : Rules (Rill.Sub (Earlier p) r q) m := by
  have v := w.long (a := r) (by have := w.pos;omega) hq (hb.trans (by decide))
  change Rules (Earlier (lane p r q)) m
  refine ⟨?_,?_,?_⟩
  · intro i hi _
    simpa only [Rise,Earlier,sub_add_cancel] using v.either (by omega : -100 ≤ i-1)
  · intro a b ha hl ht hj hk
    have low : -2^24*M ≤ r+q*a := by
      have := mul_le_mul_of_nonneg_left ha hq.pos.le
      have := w.pos;omega
    have up : r+q*b-(r+q*a) ≤ (rad+132000)*M := by
      have hh := mul_le_mul hb (show b-a ≤ 2*M+2 by omega) (by omega) (by decide)
      rw [mul_sub] at hh
      have := w.pos
      norm_num [rad];omega
    apply w.apart low (by gcongr;exact hq.pos) up hq (hb.trans (by decide))
    · rw [Int.add_mul_emod_self_left,Int.add_mul_emod_self_left]
    · simpa only [Tide.Asc,Jump,Earlier,lane,mul_add,mul_one,←add_assoc,mul_comm q 2] using hj
    simpa only [Tide.Asc,Jump,Earlier,lane,mul_add,mul_one,←add_assoc,mul_comm q 2] using hk
  intro a ha _ hj
  exact childJump v.band (by norm_num) (by omega) hj

theorem valve (w : Purse p (8*m)) : Gate (Earlier p) m := by
  have hr : Rules (Earlier p) (2*(8*m)) := by
    have hh := rules w (q := 1) ⟨0,rfl⟩ (by decide) (r := 0) le_rfl le_rfl
    rwa [show Rill.Sub (Earlier p) 0 1=Earlier p by funext x y;simp [Rill.Sub]] at hh
  have hm := w.pos
  have hp (i : ℕ) (hi : i < 2) : (2:ℤ)^(i+1) ≤ 18 :=
    (pow_le_pow_right₀ (by decide) (show i+1 ≤ 2 by omega)).trans (by decide)
  refine ⟨⟨hr,?_,?_⟩,?_⟩
  · intro x y hx hx' hy hy' hg i hi
    exact w.base.arrive (by omega) (by omega) (by norm_num [start];omega) hg
      (by positivity) (by rw [pow_succ,Int.mul_emod_left]) (hp i hi)
  · intro x y hx hx' hy hy' hg i hi
    exact w.base.leave (by omega) (by omega) (by norm_num [start];omega) hg
      (by positivity) (by rw [pow_succ,Int.mul_emod_left]) (hp i hi)
  intro r hr
  refine ⟨rules w ⟨1,rfl⟩ (by decide) (by unfold Bit at hr;omega) (by omega),?_⟩
  intro s hs
  rw [show Rill.Sub (Rill.Sub (Earlier p) r 2) s 2 =
    Rill.Sub (Earlier p) (r+2*s) 4 by funext i j;simp only [Rill.Sub];ring_nf]
  exact rules w ⟨2,rfl⟩ (by decide) (by unfold Bit at *;omega) (by omega)

end Erdos195.Surf

import Erdos195.ReefPulse
import Erdos195.ReefGuide
import Erdos195.BranchInvoice

/-! # A whole block of digits at one fixed chronological cut -/

namespace Erdos195.Reef
open Branch Branch.Grid

/-- Linear prices in physical coordinates. -/
def bill (C : ℤ) : Budget where
  scale := C
  rate := fun i => i
  mono := monotone_id
  cheap := by simpa using cheap_linear 0

theorem raise (C : ℤ) (k d e : ℕ) :
    128*fee (bill C) (k+d+e) = 2^d * (128*fee (bill C) (k+e)) := by
  simp only [fee,bill,pow_add];ring

variable {M : Budget} {j L H C : ℤ} {k d n N : ℕ}

theorem skip {v : Grid M k} (b : ℕ) (s : Stock v n L H d) (hd : b+1 ≤ d) (z : ℤ) :
    ∃ w : Grid M (k+(b+1)), w.p=v.p ∧ w.w=v.w ∧ w.r=v.u z ∧ Stock w n L H (d-(b+1)) := by
  induction b with
  | zero =>
    exact ⟨v.down z,rfl,rfl,rfl,(s.trim (show d-1+1 ≤ d by omega)).down _⟩
  | succ b ih =>
    obtain ⟨w,hw,hv,hr,hs⟩ := ih (by omega)
    refine ⟨w.down 0,hw,hv,by simp [Grid.down,u,hr],?_⟩
    exact (hs.trim (show d-(b+1+1)+1 ≤ d-(b+1) by omega)).down _

variable {v : Grid (bill C) k}

/-- Advance by N levels, with the old debt and net sizes. The first
digit is chosen by the local phase, not by the guide. -/
theorem stride (a : Guide N) (hk : N ∣ k) (s : Stock v n L H d)
    (hd : 16+N ≤ d) (hw : v.w = a.tax) (hc : a.cost k v.r ≤ 10*N)
    (hp : 128*fee (bill C) (k+(16+N)) ≤ H) :
    ∃ i, i=k+N ∧ ∃ (w : Grid (bill C) i) (Y : ℤ), w.p=v.p ∧ w.w=a.tax ∧
      a.cost i w.r ≤ 10*N ∧ 128*fee (bill C) (i+(16+N)) ≤ Y ∧ Stock w n H Y d := by
  have lv : v.Live (16+N) := by
    unfold Live Grid.tax
    rw [hw]
    exact a.live _ _ _ (by unfold Guide.cap;omega)
  obtain ⟨j,Y,hY,hy⟩ := leap N s (by omega) (by omega) lv hp
  obtain ⟨z,hz⟩ := a.lift k (v.u j) hk
  rw [show a.cost k (v.u j) = a.cost k v.r from a.translate _ _ _] at hz
  obtain ⟨w,hp',hw',hr,hs⟩ := skip (N-2) hy (by omega) (2*z)
  let i := k+1+(N-2+1)
  have he : i=k+N := by unfold i;have := a.size;omega
  refine ⟨i,he,w,Y,hp',hw'.trans hw,?_,?_,hs.trim (by omega)⟩
  · rw [hr,show (v.down j).u (2*z) = v.u j+2^(k+2)*z by rw [down_u];unfold u;rw [pow_add];ring]
    rw [he]
    exact hz.trans hc
  · rw [he,raise]
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
        (Nat.le_succ N)) (by have := s.pos;omega)).trans hY)

end Erdos195.Reef

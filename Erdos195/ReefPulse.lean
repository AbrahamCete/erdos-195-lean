import Erdos195.BranchLeaf

/-!
# An arbitrarily long return in the slow sibling

This trade is local. Spending t extra levels of comparison coverage
permits a fast descent which pays for t unrestricted steps afterwards,
both in the depth of the nets and in the height of the cut.
-/

namespace Erdos195.Reef
open Beacon Branch Branch.Grid

variable {M : Budget} {j L H : ℤ} {k d n : ℕ} {v : Grid M k}

theorem pulse (t : ℕ) (s : Stock v n L H d) (hd : 15 ≤ d)
    (hj : Phase v.q j) (lv : v.Live (15+t)) (hp : 128*fee M (k+(15+t)) ≤ H) :
    ∃ Y ≥ 2^(t+1)*H, Return v n j H Y (t+1) d := by
  induction t generalizing k v j L H with
  | zero =>
    obtain ⟨Y,hY,hy⟩ := Grid.next s hd hj lv hp
    exact ⟨Y,by simpa using hY,hy.send hj.bit⟩
  | succ t ih =>
    have := fee_mono v.pos.le (show k+15 ≤ k+(15+(t+1)) by omega)
    have := s.pos
    obtain ⟨Z,hZ,hz⟩ := Grid.next s hd hj (lv.trim (by omega)) (by omega)
    have ls : (v.down j).Live (15+t) := lv.down _
    obtain ⟨l,hl⟩ := ls.phase
    have hc : 128*fee M (k+1+(15+t)) ≤ Z := by
      rw [show k+1+(15+t)=k+(15+(t+1)) by omega]
      omega
    obtain ⟨Y,hY,hy⟩ := ih hz hl ls hc
    exact ⟨Y,by rw [pow_succ _ (t+1),mul_assoc]
                exact (mul_le_mul_of_nonneg_left hZ (by positivity)).trans hY,
      hy.up hj.bit (by omega)⟩

theorem leap (t : ℕ) (s : Stock v n L H d) (hd : 16 ≤ d) (ht : t+3 ≤ d)
    (lv : v.Live (16+t)) (hp : 128*fee M (k+(16+t)) ≤ H) :
    ∃ j Y, 2^(t+1)*H ≤ Y ∧ Stock (v.down j) n H Y (d+(t+1)) := by
  obtain ⟨j,hj⟩ := lv.phase
  have ls : (v.down (1-j)).Live (15+t) := by
    exact (lv.trim (show 15+t+1 ≤ 16+t by omega)).down _
  obtain ⟨l,hl⟩ := ls.phase
  have h₁ := (s.trim (show d-1+1 ≤ d by omega)).down (1-j)
  obtain ⟨Y,hY,w⟩ := pulse t h₁ (by omega) hl ls (by
    rw [show k+1+(15+t)=k+(16+t) by omega];exact hp)
  have := fee_mono v.pos.le (show k+2 ≤ k+(16+t) by omega)
  obtain ⟨Z,hZ,hz⟩ := fork s (lv.trim (by omega)) (by omega) hj hl w (by omega) (by omega)
  exact ⟨j,Z,hY.trans hZ,hz.trim (by omega)⟩

end Erdos195.Reef

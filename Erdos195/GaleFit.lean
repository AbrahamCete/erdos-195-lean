import Erdos195.GaleBand

/-! # Fitting the fastest available rows for each mesh -/

namespace Erdos195.Gale
open Erdos195.Squall Finset

def Fits (X k B D : ℕ) := 256*B*(guard k+2)^2*D ≤ X

variable {p : Ranking} {X T k D m B : ℕ}

theorem guard_bound {k : ℕ} (hk : 7 ≤ k) :
    k^2 ≤ guard k+2 ∧ guard k+2 ≤ 32768*k^2 := by
  unfold guard quota
  constructor <;> nlinarith

theorem Fits.band (v : Fits (2^k) k B D) (hb : 0 < B) (hd : 0 < D)
    (hu : B ≤ guard k+2) :
    ∃ m, Band (2^k) k B D m ∧ D*m*m ≤ 4*B*2^k ∧ 8*B*(guard k+2) ≤ m ∧
      4*(2*(guard k+1)*(D*m)) ≤ 2^k := by
  let G := guard k+2
  have hg : 0 < G := by unfold G;omega
  change 256*B*G^2*D ≤ 2^k at v
  have he : B ≤ 2^k :=
    le_trans (show B ≤ 256*B*G^2*D by
      exact le_trans (show B ≤ 256*B by omega)
        ((Nat.le_mul_of_pos_right _ (pow_pos hg 2)).trans
          (Nat.le_mul_of_pos_right _ hd))) v
  have hv : ∃ j : ℕ, B*2^k ≤ D*2^j*2^j := by
    refine ⟨k,Nat.mul_le_mul_right _ (he.trans (Nat.le_mul_of_pos_left _ hd))⟩
  let j := Nat.find hv
  let m := 2^j
  have hj : j ≤ k := Nat.find_min' hv
    (Nat.mul_le_mul_right _ (he.trans (Nat.le_mul_of_pos_left _ hd)))
  have hm : 0 < m := by unfold m;positivity
  have hw : B*2^k ≤ D*m*m := Nat.find_spec hv
  have hs : D*m*m ≤ 4*B*2^k := by
    by_cases hz : j = 0
    · have h₀ : D ≤ 2^k := (Nat.le_mul_of_pos_left D (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 256) hb) (pow_pos hg 2))).trans v
      simpa only [m,hz,pow_zero,mul_one] using
        h₀.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 4*B))
    have h₀ := Nat.find_min hv (show j-1 < j by omega)
    have h₁ : m=2^(j-1)*2 := by unfold m;rw [←pow_succ,Nat.sub_add_cancel (by omega)]
    rw [h₁]
    linarith
  have h₁ : 8*G*(D*m) ≤ 2^k := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    calc
      _ = 64*G^2*D*(D*m*m) := by ring
      _ ≤ 64*G^2*D*(4*B*2^k) := Nat.mul_le_mul_left _ hs
      _ = (256*B*G^2*D)*2^k := by ring
      _ ≤ (2^k)^2 := by rw [sq (2^k)];exact Nat.mul_le_mul_right _ v
  refine ⟨m,⟨hd,⟨j,hj,rfl⟩,hw,?_,?_⟩,hs,?_,?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)).trans h₁
  · change 4*G*(D*m) ≤ 2^k
    linarith
  · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hd hm)
    change 8*B*G*(D*m) ≤ m*(D*m)
    linarith only [Nat.mul_le_mul_left B h₁,hw]
  · unfold G at h₁
    linarith only [h₁,Nat.mul_pos hd hm]

end Erdos195.Gale

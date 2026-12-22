import Erdos195.SurfMove

/-! # Transport along a single surviving column -/

namespace Erdos195.Surf
open Erdos195.Span Finset

variable {p : Ranking} {Z : Stop} {T i B n H : ℕ} {a s x y r L : ℤ}

private theorem position (w : ℤ) (hw : 0 < w) (hs : s ≤ x) (hb : x < s+H*w)
    (hx : w ∣ x-r) :
    ∃ j ∈ range H, x = s+j*w+(r-(s+j*w))%w := by
  let k := (x-s)/w
  have hk : 0 ≤ k := Int.ediv_nonneg (by omega) hw.le
  have ht : k < H := (Int.ediv_lt_iff_lt_mul hw).mpr (by omega)
  have hh : x-(s+k*w)=(x-s)%w := by
    unfold k;linarith [Int.emod_add_mul_ediv (x-s) w]
  refine ⟨k.toNat,mem_range.mpr (by omega),?_⟩
  have he : (r-(s+k*w))%w=(x-(s+k*w))%w :=
    Int.modEq_iff_dvd.mpr (by rw [show x-(s+k*w)-(r-(s+k*w))=x-r by ring];exact hx)
  rw [Int.toNat_of_nonneg hk,he,hh,Int.emod_emod]
  omega

def Safe (p : Ranking) (Z : Stop) (T H i : ℕ) (s r : ℤ) :=
  ∀ j ∈ range H, ¬Pass p Z T i (s+j*8^i) r

theorem Safe.drag (v : Safe p Z T H i s r) (hz : ¬ Z.mark (3*i) r)
    (hx : 8^i ∣ x-r) (hy : 8^i ∣ y-r) (hs : s ≤ x)
    (hl : x ≤ y) (hu : y < s+H*8^i) (ha : T ≤ p x) : T ≤ p y := by
  have step (u : ℤ) (he : 8^i ∣ u-r) (hl : s ≤ u) (ht : u ≤ y) (he' : T ≤ p u) :
      T ≤ p (u+8^i) := by
    obtain ⟨j,hj,hj'⟩ := position _ (by positivity) hl (ht.trans_lt hu) he
    by_contra! h
    apply v j hj
    unfold Pass
    rw [←hj']
    exact ⟨fun hm => hz (Z.tile _ (by rw [radix];exact he) hm),he',h⟩
  obtain ⟨t,ht⟩ := (show (8:ℤ)^i ∣ y-x by
    rw [show y-x=y-r-(x-r) by ring];exact dvd_sub hy hx)
  have hw : (0:ℤ) < 8^i := by positivity
  have hh : 0 ≤ t := nonneg_of_mul_nonneg_right (by omega : 0 ≤ 8^i*t) hw
  have go (k : ℕ) (hk : (k:ℤ) ≤ t) : T ≤ p (x+8^i*k) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [Nat.cast_succ,mul_add,mul_one,←add_assoc]
      apply step _ _ _ _ (ih (by omega))
      · rw [show x+8^i*k-r=x-r+8^i*k by omega]
        exact dvd_add hx (dvd_mul_right _ _)
      · exact hs.trans (le_add_of_nonneg_right (by positivity))
      have := mul_le_mul_of_nonneg_left (show (k:ℤ) ≤ t by omega) hw.le
      omega
  have hh' := go t.toNat (by omega)
  rwa [Int.toNat_of_nonneg hh,←ht,add_sub_cancel] at hh'

def Clear (p : Ranking) (Z : Stop) (T B n H : ℕ) (L r : ℤ) :=
  ∀ i ∈ Ico B (n+1), Safe p Z T H i 0 r ∧ Safe p Z T H i (max 0 (L-8^(i+1))) r

def Ends (p : Ranking) (T i : ℕ) (L r : ℤ) :=
  (∀ x, 0 ≤ x → x < 8^i → 8^i ∣ x-r → T ≤ p x) ∧
  (∀ x, L-8^i ≤ x → x < L → 8^i ∣ x-r → p x < T)

end Erdos195.Surf

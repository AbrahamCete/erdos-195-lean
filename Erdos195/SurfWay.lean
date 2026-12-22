import Erdos195.SurfDrag

/-! # Joining the two strips by growing the width in batches of three bits -/

namespace Erdos195.Surf
open Finset

variable {p : Ranking} {Z : Stop} {T i B n H : ℕ} {a s x y r L : ℤ}

private theorem first (r : ℤ) (i : ℕ) :
    0 ≤ r%8^i ∧ r%8^i < 8^i ∧ 8^i ∣ r%8^i-r :=
  ⟨Int.emod_nonneg _ (by positivity),Int.emod_lt_of_pos _ (by positivity),
    Int.modEq_iff_dvd.mp (Int.emod_emod _ _).symm⟩

private theorem rem_bound {w : ℤ} (hw : 0 < w) (hy : 0 ≤ y) : y%w ≤ y := by
  have hh := mul_nonneg hw.le (Int.ediv_nonneg hy hw.le)
  have := Int.emod_add_mul_ediv y w;omega

private theorem last (L r : ℤ) (i : ℕ) :
    ∃ y : ℤ, L-8^i ≤ y ∧ y < L ∧ 8^i ∣ y-r := by
  obtain ⟨hl,hu,he⟩ := first (L-1-r) i
  exact ⟨L-1-(L-1-r)%8^i,by omega,by omega,by
    rw [show L-1-(L-1-r)%8^i-r= -((L-1-r)%8^i-(L-1-r)) by ring]
    exact dvd_neg.mpr he⟩

private theorem next (v : Ends p T i L r)
    (u : Safe p Z T H i 0 r) (w : Safe p Z T H i (max 0 (L-8^(i+1))) r)
    (hz : ¬ Z.mark (3*i) r) (hH : 8 ≤ H) (hL : 8^(i+1) ≤ L) :
    Ends p T (i+1) L r := by
  have hh : (8:ℤ)^(i+1) ≤ H*8^i := by
    rw [pow_succ'];gcongr;omega
  have hs : max 0 (L-8^(i+1)) = L-8^(i+1) := max_eq_right (by omega)
  rw [hs] at w
  constructor
  · intro y hy hb he
    have hg := dvd_trans (pow_dvd_pow (8:ℤ) (Nat.le_succ i)) he
    obtain ⟨hl,hu,ha⟩ := first r i
    have hx : r%8^i ≤ y := by
      rw [←(show y%8^i=r%8^i from Int.modEq_iff_dvd.mpr (by rw [←neg_sub];exact dvd_neg.mpr hg))]
      exact rem_bound (by positivity) hy
    exact u.drag hz ha hg hl hx (by omega) (v.1 _ hl hu ha)
  intro x hx hb he
  have hg := dvd_trans (pow_dvd_pow (8:ℤ) (Nat.le_succ i)) he
  obtain ⟨y,hy,hu,ha⟩ := last L r i
  have hxy : x ≤ y := by
    obtain ⟨j,hj⟩ := (show (8:ℤ)^i ∣ x-y by
      rw [show x-y=x-r-(y-r) by ring];exact dvd_sub hg ha)
    by_contra! h
    have hj' := pos_of_mul_pos_right (show 0 < 8^i*j by omega) (by positivity : 0 ≤ (8:ℤ)^i)
    have := le_mul_of_one_le_right (by positivity : (0:ℤ) ≤ 8^i) (show 1 ≤ j from hj')
    omega
  by_contra! ht
  exact (not_lt.mpr (w.drag hz hg ha hx hxy (by omega) ht)) (v.2 _ hy hu ha)

theorem Clear.block (w : Clear p Z T B n H L r) (hz : ¬ Z.mark (3*n) r)
    (hH : 8 ≤ H) (hb : B ≤ n) (hl : 8^B ≤ L) (hu : L ≤ H*8^n)
    (v : Ends p T B L r) : False := by
  have go (k : ℕ) (hk : B ≤ k) (hm : k ≤ n) (he : 8^k ≤ L) :
      Ends p T k L r := by
    induction k, hk using Nat.le_induction with
    | base => exact v
    | succ k hk ih =>
      have hh := w k (mem_Ico.mpr ⟨hk,by omega⟩)
      exact next (ih (by omega) ((pow_le_pow_right₀ (by decide)
        (Nat.le_succ k)).trans he)) hh.1 hh.2 (fun hc =>
          hz (Z.grow (by omega) hc)) hH he
  obtain ⟨k,hk,hkn,hL,hU⟩ :
      ∃ k : ℕ, B ≤ k ∧ k ≤ n ∧ 8^k ≤ L ∧ L ≤ H*8^k := by
    by_cases h : 8^n ≤ L
    · exact ⟨_,hb,le_rfl,h,hu⟩
    have hh : 0 ≤ L := (by positivity : (0:ℤ) ≤ 8^B).trans hl
    have hn : L.toNat < 8^n := by exact_mod_cast (show (L.toNat:ℤ)<8^n by omega)
    let k := Nat.log 8 L.toNat
    have hk : B ≤ k := Nat.le_log_of_pow_le (by decide)
      (by exact_mod_cast (show (8:ℤ)^B ≤ L.toNat by omega))
    have hj : 0 < L := (by positivity : (0:ℤ) < 8^B).trans_le hl
    have hv : 8^k ≤ L.toNat := Nat.pow_log_le_self _ (by omega)
    have hy : (8:ℤ)^k ≤ L.toNat := by exact_mod_cast hv
    have hx : (L.toNat:ℤ) < 8^(k+1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 8) L.toNat
    have hs : (8:ℤ)^(k+1) ≤ H*8^k := by rw [pow_succ'];gcongr;omega
    exact ⟨k,hk,le_of_not_gt fun h' => hn.not_ge
      ((Nat.pow_le_pow_right (by decide) h'.le).trans hv),by omega,by omega⟩
  have h := go k hk hkn hL
  obtain ⟨y,hy,hy',ha⟩ := last L r k
  obtain ⟨hh,ht,he⟩ := first r k
  have hx : r%8^k ≤ y := by
    rw [←(show y%8^k=r%8^k from Int.modEq_iff_dvd.mpr (by rw [←neg_sub];exact dvd_neg.mpr ha))]
    exact rem_bound (by positivity) (by omega)
  have hc := (w k (mem_Ico.mpr ⟨hk,by omega⟩)).1
  exact (not_lt.mpr (hc.drag (fun g => hz (Z.grow (by omega) g))
    he ha hh hx (by omega) (h.1 _ hh ht he))) (h.2 _ hy hy' ha)

end Erdos195.Surf

import Erdos195.RadixAudit

/-! # The obstruction built into every fixed-radix interleaving -/

namespace Erdos195.Radix.Data.Valid
open Mantissa

variable {D : Data} (v : D.Valid)

include v in
/-- Take a cyclic minimum among the possible third terms. -/
theorem minimum (n : ℕ) (u h : ℤ) (hu : h%D.L ≠ 0) :
    ∃ a : ℤ, u ≤ a ∧ a < u+D.L ∧ D.digit n (a+2*h) < D.digit n (a+3*h) := by
  have hp := v.posInt
  obtain ⟨a, ha, hm⟩ := Finset.exists_min_image (Finset.Ico u (u+D.L))
    (fun x : ℤ => D.digit n (x+2*h)) (Finset.nonempty_Ico.mpr (by omega))
  obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp ha
  let b := u + (a+h-u) % D.L
  have hb : u ≤ b ∧ b < u+D.L := by
    have := Int.emod_nonneg (a+h-u) hp.ne'
    have := Int.emod_lt_of_pos (a+h-u) hp
    unfold b; omega
  have he : (b+2*h)%D.L = (a+3*h)%D.L := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    rw [show b+2*h-(a+3*h) = (a+h-u)%D.L-(a+h-u) by unfold b; ring]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod _ _)
  have ht := hm b (Finset.mem_Ico.mpr hb)
  rw [(v.digit_eq n _ _).mpr he] at ht
  refine ⟨a, hl, hr, lt_of_le_of_ne ht ?_⟩
  intro hh
  have hf := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp ((v.digit_eq n _ _).mp hh.symm)
  rw [show a+3*h-(a+2*h) = h by omega] at hf
  contradiction

/-- At every scale, all nonzero lane-steps in a full factor-two
window occur, with a start in the fixed inner interval. -/
theorem wall (hR : D.L ≤ D.R) (n : ℕ) (h : ℤ)
    (hu : h%D.L ≠ 0) (hl : D.radius (n+1) ≤ 2*h.natAbs) (hr : h.natAbs < D.radius (n+1)) :
    ∃ a, mag a < D.L ∧ D.R ≤ mag (a+h) ∧ Walk v.rank a h := by
  let r := D.radius n
  let s := D.radius (n+1)
  have hb : D.L ≤ r := hR.trans (show D.R ≤ D.radius n by
    simpa [radius] using v.rad_mono.monotone (Nat.zero_le n))
  have hs : 4*r ≤ s := by
    unfold s r
    rw [radius_succ, mul_comm 4]
    exact Nat.mul_le_mul_left _ v.radix
  have ht : 4*s ≤ D.radius (n+2) := by
    rw [mul_comm 4, radius_succ _ (n+1)]
    exact Nat.mul_le_mul_left _ v.radix
  let u : ℤ := if 0 < h then
      (if h.natAbs+D.L ≤ s then 0 else -(D.L:ℤ))
    else (if h.natAbs+D.L ≤ s then -(D.L:ℤ) else 0)
  obtain ⟨a, ha, ha', hd⟩ := v.minimum n u h hu
  have hp := v.pos
  have hbox : mag a < D.L ∧ D.Shell n (a+h) ∧ D.Shell (n+1) (a+2*h) ∧
      D.Shell (n+1) (a+3*h) := by
    change s ≤ 2*h.natAbs at hl
    change h.natAbs < s at hr
    change mag a < D.L ∧ (r ≤ mag (a+h) ∧ mag (a+h) < s) ∧
      (s ≤ mag (a+2*h) ∧ mag (a+2*h) < D.radius (n+2)) ∧
      s ≤ mag (a+3*h) ∧ mag (a+3*h) < D.radius (n+2)
    simp only [← not_lt, mag_lt]
    unfold u at ha ha'
    split_ifs at ha ha' <;> omega
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hbox
  have hs' : D.R ≤ D.radius n := by
    simpa [radius] using v.rad_mono.monotone (Nat.zero_le n)
  exact ⟨a, h₁, hs'.trans h₂.1, lt_of_lt_of_le ((v.cut n a).mpr (h₁.trans_le hb)) (v.bounds h₂).1,
    lt_of_lt_of_le (v.bounds h₂).2 (v.bounds h₃).1, v.lanes h₃ h₄ hd⟩

private theorem slot {e : ℕ} (he : 0 < e) {q y : ℕ} (hq : q < y) (hy : y ≤ q*2^e) :
    ∃ k, k < e ∧ y ≤ 2*(q*2^k) ∧ q*2^k < y := by
  have hu : y ≤ 2*(q*2^(e-1)) := by
    rw [show 2*(q*2^(e-1)) = q*2^(e-1+1) by rw [pow_succ]; ring, Nat.sub_add_cancel he]
    exact hy
  have hx : ∃ k : ℕ, y ≤ 2*(q*2^k) := ⟨_, hu⟩
  have hl := Nat.find_min' hx hu
  refine ⟨Nat.find hx, by omega, Nat.find_spec hx, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hx) with hz | hp
  · rw [hz, pow_zero, mul_one]; exact hq
  · have hh := Nat.find_min hx (show Nat.find hx - 1 < Nat.find hx by omega)
    rw [show 2*(q*2^(Nat.find hx-1)) = q*2^(Nat.find hx-1+1) by rw [pow_succ]; ring,
        Nat.sub_add_cancel hp] at hh
    exact not_le.mp hh

/-- Every odd part at least the inner base radius occurs in each sign
at some exponent strictly below the radix exponent. -/
theorem large (hR : D.L ≤ D.R) {e : ℕ} (he : 0 < e) (hL : D.L = 2^e)
    (q : ℤ) (ho : q%2 = 1) (hq : D.R ≤ q.natAbs) :
    ∃ k : ℕ, k < e ∧ ∃ a, mag a < D.L ∧ D.R ≤ mag (a+q*2^k) ∧ Walk v.rank a (q*2^k) := by
  let n := v.stage (q.natAbs:ℤ)
  have hm : mag (q.natAbs:ℤ) = q.natAbs := by unfold mag; split <;> omega
  have hl : D.radius n ≤ q.natAbs := by
    rcases Nat.eq_zero_or_pos n with hz | hp
    · simpa [hz, radius] using hq
    · have h := (v.lower (q.natAbs:ℤ) (show v.stage (q.natAbs:ℤ) = n-1+1 by
        change n = _; omega)).1
      rwa [Nat.sub_add_cancel hp, hm] at h
  have hu : q.natAbs < D.radius (n+1) := by
    have h := v.upper (q.natAbs:ℤ)
    rwa [hm] at h
  have hy : D.radius (n+1) ≤ q.natAbs*2^e := by
    rw [radius_succ, ← hL]
    exact Nat.mul_le_mul_right _ hl
  obtain ⟨k, hk, ha, hb⟩ := slot he hu hy
  have hh : (q*2^k).natAbs = q.natAbs*2^k := by rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
  refine ⟨k, hk, v.wall hR n _ ?_ (by rwa [hh]) (by rwa [hh])⟩
  intro hz
  have h₂ : (2:ℤ)^(k+1) ∣ q*2^k := by
    have hx : (D.L:ℤ) = 2^e := by exact_mod_cast hL
    exact dvd_trans (show (2:ℤ)^(k+1) ∣ (D.L:ℤ) by rw [hx]; exact pow_dvd_pow _ hk)
      (Int.dvd_of_emod_eq_zero hz)
  rw [pow_succ, mul_comm q] at h₂
  have := Int.emod_eq_zero_of_dvd ((mul_dvd_mul_iff_left (by positivity : (2:ℤ)^k ≠ 0)).mp h₂)
  omega

end Erdos195.Radix.Data.Valid

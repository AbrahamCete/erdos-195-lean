import Erdos195.RadixFinite

/-! # Kernel-checkable finite seam criterion -/

namespace Erdos195.Radix
open Mantissa

def Orbit (p : Ranking) (q : ℤ) := ∀ (k : ℕ) (x : ℤ),
  ¬Walk p x (q*2^k) ∧ ¬Walk p x (-q*2^k)

namespace Data

def trial (D : Data) (h a : ℤ) : Bool :=
  if mag a < D.radius 1 ∧ mag (a+h) < D.radius 1 then
    !(decide (D.probe a < D.probe (a+h)) && decide (D.probe (a+h) < D.probe (a+2*h)) &&
      decide (D.probe (a+2*h) < D.probe (a+3*h)))
  else true

def audit (D : Data) (m : ℕ) (q : ℤ) : Bool :=
  (List.range m).all fun k => sweep m (-(D.radius 1:ℤ)) (D.trial (q*2^k))

abbrev Short (D : Data) (e : ℕ) (q : ℤ) := ∀ k : Fin e,
  (q*2^k.val)%D.L ≠ 0 ∧ 3*(q*2^k.val).natAbs ≤ D.radius 2 - D.radius 1

abbrev Pass (D : Data) (m e : ℕ) (q : ℤ) : Prop :=
  0 < e ∧ (D.L:ℤ) = 2^e ∧ 2*D.radius 1 ≤ 2^m ∧ q ≠ 0 ∧
  D.Short e q ∧ D.Short e (-q) ∧ D.audit m q = true ∧ D.audit m (-q) = true

variable {D : Data} {m e : ℕ} {q : ℤ}

theorem seam_of_audit (hm : 2*D.radius 1 ≤ 2^m) (hq : q ≠ 0)
    (ht : D.audit m q = true) : D.Seam q := by
  intro k a ha hb
  have ha' := mag_lt.mp ha
  have hb' := mag_lt.mp hb
  have hh : 2^k ≤ (q*2^k).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    exact le_mul_of_one_le_left (by positivity) (show 1 ≤ q.natAbs by omega)
  have hk : k < m := by
    by_contra! h
    have hu := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) h
    omega
  have hu : (2:ℤ)*(D.radius 1) ≤ 2^m := by exact_mod_cast hm
  have hs := List.all_eq_true.mp ht k (List.mem_range.mpr hk)
  have hr := of_sweep hs (x := a) ha'.1 (by omega)
  intro hw
  simp [trial, ha, hb, hw.1, hw.2.1, hw.2.2] at hr

theorem Valid.orbit (v : D.Valid) (h : D.Pass m e q) : Orbit v.rank q := by
  obtain ⟨he, hL, hm, hq, hp, hn, ht, hu⟩ := h
  intro k x
  exact ⟨v.lift he hL (fun j hj => hp ⟨j,hj⟩) (seam_of_audit hm hq ht) k x,
    v.lift he hL (fun j hj => hn ⟨j,hj⟩) (seam_of_audit hm (neg_ne_zero.mpr hq) hu) k x⟩

end Data
end Erdos195.Radix

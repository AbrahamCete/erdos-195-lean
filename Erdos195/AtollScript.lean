import Erdos195.AtollRaw

/-! # An arbitrary online prescription of 2-adic digits -/

namespace Erdos195.Atoll
open Reef

/-- Acceptance of the next digit must depend only on the prefix
including that digit. At least one choice must always be accepted. -/
structure Script where
  ok : ℕ → ℤ → Prop
  localize : ∀ {i : ℕ} {x y : ℤ}, (2:ℤ)^(i+1) ∣ x-y → (ok i x ↔ ok i y)
  next : ∀ (i : ℕ) (x : ℤ), ∃ z, ok i (x+2^i*z)

namespace Script

/-- Output the next digit after seeing the earlier low bits. Only
the parity of the answer matters. -/
def digits (f : ℕ → ℤ → ℤ) : Script where
  ok i x := (2:ℤ)^(i+1) ∣ x-(x%2^i+2^i*f i (x%2^i))
  localize := by
    intro i x y h
    have hh := (pow_dvd_pow _ (Nat.le_succ i)).trans h
    have he := Int.modEq_iff_dvd.mpr hh
    change y%2^i=x%2^i at he
    rw [he]
    exact ⟨fun hx => by convert dvd_sub hx h using 1;ring,
           fun hy => by convert dvd_add hy h using 1;ring⟩
  next := by
    intro i x
    refine ⟨f i (x%2^i)-x/2^i,?_⟩
    rw [Int.add_mul_emod_self_left,mul_sub]
    have := Int.emod_add_mul_ediv x (2^i)
    rw [show x+(2^i*f i (x%2^i)-2^i*(x/2^i))-(x%2^i+2^i*f i (x%2^i))=0 by omega]
    exact dvd_zero _

variable (s : Script)

/-- Any finite band can be filled perfectly after any prefix. -/
theorem fill (k m : ℕ) (x : ℤ) : ∃ y : ℤ, (2:ℤ)^k ∣ y-x ∧
    ∀ i, k ≤ i → i < k+m → s.ok i y := by
  induction m with
  | zero => exact ⟨x,by simp,by intro i hi hu;omega⟩
  | succ m ih =>
    obtain ⟨y,hy,hu⟩ := ih
    obtain ⟨z,hz⟩ := s.next (k+m) y
    have he : (2:ℤ)^(k+m) ∣ y+2^(k+m)*z-y := ⟨z,by ring⟩
    refine ⟨y+2^(k+m)*z,?_,fun i hi hl => ?_⟩
    · rw [show y+2^(k+m)*z-x = y+2^(k+m)*z-y+(y-x) by ring]
      exact dvd_add ((pow_dvd_pow _ (by omega : k ≤ k+m)).trans he) hy
    rcases lt_or_eq_of_le (show i ≤ k+m by omega) with he'|rfl
    · exact (s.localize ((pow_dvd_pow _ he').trans he)).mpr (hu i hi he')
    exact hz

/-- Pull a prescription back past an already fixed prefix and an
arbitrary odd dilation. The next bit can still be chosen freely. -/
def pull (k : ℕ) (r d : ℤ) (hd : Odd d) : Script where
  ok i x := s.ok (k+i) (r+(d*2^k)*x)
  localize := by
    rintro i x y ⟨z,hz⟩
    apply s.localize
    refine ⟨d*z,?_⟩
    rw [show r+d*2^k*x-(r+d*2^k*y)=d*2^k*(x-y) by ring,hz,add_assoc k,pow_add _ k]
    ring
  next := by
    intro i x
    obtain ⟨z,hz⟩ := s.next (k+i) (r+d*2^k*x)
    obtain ⟨b,c,hc⟩ := adjust hd 1 z
    refine ⟨b,(s.localize ?_).mpr hz⟩
    refine ⟨c,?_⟩
    rw [pow_succ,pow_add]
    linear_combination 2^k*2^i*hc

end Script

end Erdos195.Atoll

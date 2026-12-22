import Erdos195.AtollShadow

/-! # One coherent sequence of columns common to all odd lattices -/

namespace Erdos195.Atoll
open Reef Filter

/-- All apertures, start levels and time cuts with a fixed factor.
It is the absolute position r+d*y which shadows Y. -/
def Occurs (p : Ranking) (Y : ℕ → ℤ) (r d z : ℤ) :=
  ∀ J T A : ℕ, ∃ (j : ℕ) (y : ℤ), J ≤ j ∧ (2:ℤ)^j ∣ r+d*y-Y j ∧ Hit p A r d z T j y

def Tracks (p : Ranking) (Y : ℕ → ℤ) :=
  ∀ r d : ℤ, 0 < d → Odd d → ∃ z, |z| ≤ colors ∧ z%2=1 ∧ Occurs p Y r d z

variable {s : Script} {ρ : ℕ → ℕ} {p : Ranking} {r d : ℤ}

private theorem lower {j T T' A A' : ℕ} {y z : ℤ} (h : Hit p A r d z T j y)
    (ht : T' ≤ T) (ha : A' ≤ A) : Hit p A' r d z T' j y :=
  ⟨h.1,(mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (Nat.sub_le_sub_right ha 1))
    (abs_nonneg _)).trans h.2.1,ht.trans h.2.2.1,h.2.2.2⟩

theorem Voyage.tracks (v : Voyage s p ρ) : Tracks p v.Y := by
  intro r d hd ho
  have he (m : ℕ) : ∃ z, |z| ≤ colors ∧ z%2=1 ∧
      ∃ (j : ℕ) (y : ℤ), m ≤ j ∧ (2:ℤ)^j ∣ r+d*y-v.Y j ∧ Hit p m r d z m j y := by
    obtain ⟨n,hn,hh⟩ := v.covers ⟨r,d,hd,ho⟩ m
    have hz := (v.link n).2.2.2
    rw [hh] at hz
    obtain ⟨y,z,hy,hz,hz',hw⟩ := hz
    change (v.V (n+1)).col=r+d*y at hy
    refine ⟨z,hz,hz',(v.V (n+1)).len,y,?_,?_,lower hw hn (by unfold width;omega)⟩
    · have := (v.V (n+1)).early;omega
    rw [←hy,←neg_sub]
    exact dvd_neg.mpr (v.reads le_rfl)
  obtain ⟨z,hz,hz',hw⟩ := palette he
  refine ⟨z,hz,hz',fun J T A => ?_⟩
  obtain ⟨i,hi,j,y,hj,hc,hu⟩ := frequently_atTop.mp hw (max J (max T A))
  exact ⟨j,y,by omega,hc,lower hu (by omega) (by omega)⟩

/-- No assumption of density, recurrence or growth is made on p. -/
theorem atoll (s : Script) (hρ : Tendsto ρ atTop atTop)
    (hp : Function.Injective p) (h4 : FourFree p) :
    ∃ Y, Shadows s ρ Y ∧ Tracks p Y := by
  obtain ⟨v⟩ := voyage s hρ hp h4
  exact ⟨v.Y,v.shadows,v.tracks⟩

end Erdos195.Atoll

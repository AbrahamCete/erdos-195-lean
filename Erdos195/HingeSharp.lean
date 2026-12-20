import Erdos195.HingeCertificate

/-!
# Sharp two-point separator on finite windows

For arms of lengths at least 24 the obstruction frontier consists of
(24,50), (29,49), (40,40) and their reflections. Shorter arms also give
the sharp 76-point minimum, but we make no assertion about arbitrarily
long extensions of the 23-point arm.
-/

namespace Erdos195.Hinge

private def value (w i : ℕ) := (w / 128^i) % 128

private def Test (a c w : ℕ) : Prop :=
  ∀ i ∈ List.range (a+2+c), ∀ j ∈ List.range (a+2+c),
    (value w i = value w j → i = j) ∧
    (First a 2 i j → value w i < value w j) ∧
    (2*i ≤ 3*j → 3*j-2*i < a+2+c →
      value w i < value w j → value w j < value w (2*j-i) →
      value w (2*j-i) < value w (3*j-2*i) → False)

private instance (a c w : ℕ) : Decidable (Test a c w) := by
  unfold Test
  infer_instance

private theorem fits_of_test {a c : ℕ} (w : ℕ) (h : Test a c w) : Fits a 2 c := by
  refine ⟨fun i => (value w i : ℤ), ?_, ?_, ?_⟩
  · intro i j hi hj he
    exact (h i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)).1 (by omega)
  · intro i j hj hs
    have hi : i < a+2+c := by unfold First at hs; omega
    exact Int.ofNat_lt.mpr ((h i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)).2.1 hs)
  intro i j k l hi hl he ht h₁ h₂ h₃
  have v := (h i (List.mem_range.mpr hi) j (List.mem_range.mpr (by omega))).2.2
    (by omega) (by omega)
  rw [show 2*j-i = k by omega, show 3*j-2*i = l by omega] at v
  exact v (by omega) (by omega) (by omega)

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem sample23 : Fits 23 2 96 :=
  fits_of_test 216546190583246701988118350180287352342814941519678989973439098323884972997385988232040102786386193671776046519227481199994151186798339061727195759314152322575154274820533319238518991211997990407115943616895984704242021435323315075482920291592502428059016
    (by decide +kernel)

theorem sample28 : Fits 28 2 49 :=
  fits_of_test 9052580258766474231985394623097997872030742887991646269179273758779302401149826553029760439580163058471758825475050075593388877504538450194236119230028422195305564688
    (by decide +kernel)

theorem sample39 : Fits 39 2 48 :=
  fits_of_test 11836865637391128308496268170213925290384870368562290060527872206132136230348097822606386048495108805729457396631574636751136661004120634083644693388351471420541399109499282116916111919002
    (by decide +kernel)

def Forbidden (a c : ℕ) : Prop :=
  (24 ≤ a ∧ 50 ≤ c) ∨ (29 ≤ a ∧ 49 ≤ c) ∨ (40 ≤ a ∧ 40 ≤ c) ∨
    (49 ≤ a ∧ 29 ≤ c) ∨ (50 ≤ a ∧ 24 ≤ c)

theorem Forbidden.refute {a c : ℕ} (h : Forbidden a c) : ¬ Fits a 2 c := by
  intro f
  rcases h with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩
  · exact Two.impossible (f.trim i j)
  · exact Large.impossible (f.trim i j)
  · exact Equal.impossible (f.trim i j)
  · exact Large.impossible (f.flip.trim j i)
  · exact Two.impossible (f.flip.trim j i)

/-- The finite Pareto frontier, also including shorter arms up to width 96. -/
theorem frontier {a c : ℕ} (ha : 24 ≤ a ∨ c ≤ 96) (hc : 24 ≤ c ∨ a ≤ 96) :
    Fits a 2 c ↔ ¬ Forbidden a c := by
  refine ⟨fun f h => h.refute f, ?_⟩
  intro hn
  unfold Forbidden at hn
  by_cases a₁ : a ≤ 23
  · exact sample23.trim a₁ (by omega)
  by_cases c₁ : c ≤ 23
  · exact sample23.flip.trim (by omega) c₁
  by_cases a₂ : a ≤ 28
  · exact sample28.trim a₂ (by omega)
  by_cases c₂ : c ≤ 28
  · exact sample28.flip.trim (by omega) c₂
  by_cases a₃ : a ≤ 39
  · exact sample39.trim a₃ (by omega)
  exact sample39.flip.trim (by omega) (by omega)

/-- Seventy-six points are necessary and sufficient for an obstruction
with a middle block of size two. -/
theorem sharp_hinge :
    IsLeast {n : ℕ | ∃ a c, a+2+c = n ∧ ¬ Fits a 2 c} 76 := by
  refine ⟨⟨24,50,rfl,Two.impossible⟩, ?_⟩
  rintro n ⟨a,c,rfl,hn⟩
  by_contra ht
  apply hn
  apply (frontier (by omega) (by omega)).mpr
  unfold Forbidden
  omega

end Erdos195.Hinge

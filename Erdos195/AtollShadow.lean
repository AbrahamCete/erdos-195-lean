import Erdos195.AtollVoyage

/-! # The discrepancies have density zero, even on slowly growing windows -/

namespace Erdos195.Atoll
open Reef

/-- Besides having density zero, the errors on *every* sufficiently
late interval of bits [i,j) are at most (j−i)/M + ρ(j). -/
structure Shadows (s : Script) (ρ : ℕ → ℕ) (Y : ℕ → ℤ) : Prop where
  path : Path Y
  rare : ∀ M : ℕ, ∃ J, ∀ j ≥ J, M*s.errors j (Y j) ≤ j
  localBound : ∀ M : ℕ, ∃ I, ∀ i ≥ I, ∀ j ≥ i,
    M*s.errors j (Y j)+i ≤ M*(s.errors i (Y i)+ρ j)+j

namespace Voyage
variable {s : Script} {ρ : ℕ → ℕ} {p : Ranking} (v : Voyage s p ρ)

def Y (n : ℕ) := (v.V n).col

theorem mono : Monotone fun n => (v.V n).len :=
  (strictMono_nat_of_lt_succ fun i => (v.link i).1).monotone

theorem same {i j : ℕ} (h : i ≤ j) :
    (2:ℤ)^(v.V i).len ∣ (v.V j).col-(v.V i).col := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [show (v.V (j+1)).col-(v.V i).col=
      ((v.V (j+1)).col-(v.V j).col)+((v.V j).col-(v.V i).col) by ring]
    exact dvd_add ((pow_dvd_pow _ (v.mono hj)).trans (v.link j).2.1) ih

theorem reads {i j : ℕ} (hi : i ≤ (v.V j).len) :
    (2:ℤ)^i ∣ v.Y i-(v.V j).col := by
  rcases le_total j i with h|h
  · exact (pow_dvd_pow _ hi).trans (v.same h)
  rw [←neg_sub]
  exact dvd_neg.mpr ((pow_dvd_pow _ (v.V i).early).trans (v.same h))

theorem path : Path v.Y :=
  fun i _ h => (pow_dvd_pow _ (v.V i).early).trans (v.same h)

private theorem bill {k n : ℕ} (h : k ≤ n) :
    Band s (v.V n).col (v.V k).len (v.V n).len k (charge n) := by
  induction n, h using Nat.le_induction with
  | base =>
    intro i j M hi hl hj _
    rw [show i=j by omega]
    gcongr;omega
  | succ n hn ih =>
    have he := v.link n
    have hh : Band s (v.V (n+1)).col (v.V n).len (v.V (n+1)).len k (416*width n) :=
      fun i j M ha hb hc hd => he.2.2.1 i j M ha hb hc (by omega)
    exact (ih.move he.2.1).join hh

private theorem slot {k j : ℕ} (h : (v.V k).len ≤ j) :
    ∃ n ≥ k, (v.V n).len ≤ j ∧ j < (v.V (n+1)).len := by
  have he : ∃ n, j < (v.V (n+1)).len := ⟨j,(v.V (j+1)).early⟩
  let n := Nat.find he
  have hu : j < (v.V (n+1)).len := Nat.find_spec he
  have hk : k ≤ n := by
    by_contra! hh
    exact hu.not_ge ((v.mono (show n+1 ≤ k by omega)).trans h)
  refine ⟨n,hk,?_,hu⟩
  by_cases hn : n=0
  · rw [show n=k by omega];exact h
  have := Nat.find_min he (show n-1 < n by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n),not_lt] at this

private theorem estimate (k : ℕ) {i j : ℕ} (hi : (v.V k).len ≤ i) (hj : i ≤ j) :
    ∃ e ≤ ρ j, k*e ≤ j ∧
      k*s.errors j (v.Y j)+i ≤ k*(s.errors i (v.Y i)+e)+j := by
  obtain ⟨n,hn,hl,hu⟩ := v.slot (hi.trans hj)
  have he := (v.V n).paid j hl
  refine ⟨charge (n+1),he.1,(Nat.mul_le_mul_right _ (show k ≤ n+1 by omega)).trans he.2,?_⟩
  rw [s.same (v.reads hu.le),s.same (v.reads (hj.trans hu.le))]
  exact v.bill (by omega : k ≤ n+1) i j k hi hj hu.le le_rfl

theorem shadows : Shadows s ρ v.Y := by
  refine ⟨v.path,?_,?_⟩
  · intro M
    let i := (v.V (3*M)).len
    refine ⟨i+3*M*s.errors i (v.Y i),fun j hj => ?_⟩
    obtain ⟨e,_,he,h⟩ := v.estimate (3*M) (i := i) le_rfl (show i ≤ j by omega)
    linarith
  intro M
  refine ⟨(v.V M).len,fun i hi j hj => ?_⟩
  obtain ⟨e,he,_,h⟩ := v.estimate M hi hj
  exact h.trans (by gcongr)

end Voyage

end Erdos195.Atoll

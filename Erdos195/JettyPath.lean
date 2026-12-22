import Erdos195.JettyDuty

/-! # One coherent thin path for every lattice and every odd affine reading -/

namespace Erdos195.Jetty
open Filter Swell Reef

def Visits (p : Ranking) (Y : ℕ → ℤ) (r d c e z : ℤ) :=
  ∀ J L T : ℕ, ∃ (j : ℕ) (y : ℤ), J ≤ j ∧
    (2:ℤ)^j ∣ c+e*y-Y j ∧ swath p r d z L T j y

def Travels (p : Ranking) (Y : ℕ → ℤ) :=
  ∀ r d c e, 0 < d → Odd e → ∃ z, |z| ≤ 2^700 ∧ z%2 = 1 ∧ Visits p Y r d c e z

variable {a : Code} {P : ℕ → Ranking} {ρ : ℕ → ℕ}

theorem chain (a : Code) (hm : Monotone ρ) (hu : Tendsto ρ atTop atTop)
    (hp : ∀ i, Function.Injective (P i)) (h4 : ∀ i, FourFree (P i))
    (f : ℕ → Duty) :
    ∃ V : ℕ → Prefix a.rule ρ, (∀ i, i ≤ (V i).len) ∧ (∀ i j, i ≤ j → (V i).Ext (V j)) ∧
      ∀ i, Through a P (f i) (V i) (V (i+1)) := by
  choose g hg using fun (i : ℕ) (v : Prefix a.rule ρ) => advance a hm hu hp h4 (f i) v
  let V : ℕ → Prefix a.rule ρ := Nat.rec (Prefix.root a.rule ρ) g
  have he (i : ℕ) : Through a P (f i) (V i) (V (i+1)) := hg i (V i)
  refine ⟨V,?_,?_,he⟩
  · intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (he i).2.1)
  intro i j h
  induction j, h using Nat.le_induction with
  | base => exact ⟨le_rfl,by simp⟩
  | succ j _ ih => exact ih.trans (he j).1

private theorem floor (hu : Tendsto ρ atTop atTop) :
    ∃ σ : ℕ → ℕ, Monotone σ ∧ Tendsto σ atTop atTop ∧ ∀ i, σ i ≤ ρ i := by
  let s := fun i => {c | ∃ j, i ≤ j ∧ ρ j = c}
  let σ := fun i => sInf (s i)
  have he (i : ℕ) : ∃ j, i ≤ j ∧ ρ j = σ i := Nat.sInf_mem (s := s i) ⟨_,i,le_rfl,rfl⟩
  refine ⟨σ,?_,?_,fun i => Nat.sInf_le (s := s i) ⟨i,le_rfl,rfl⟩⟩
  · intro i j hij
    obtain ⟨k,hk,h⟩ := he j
    exact Nat.sInf_le (s := s i) ⟨k,hij.trans hk,h⟩
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨n,hn⟩ := eventually_atTop.mp (tendsto_atTop.mp hu b)
  refine eventually_atTop.mpr ⟨n,fun i hi => ?_⟩
  obtain ⟨j,hj,h⟩ := he i
  exact (hn j (hi.trans hj)).trans_eq h

/-- Countably many rankings share the path. For each ranking the
factor can depend on the lattice and the reading, not the test cuts. -/
theorem path (a : Code) (hρ : Tendsto ρ atTop atTop)
    (hp : ∀ i, Function.Injective (P i)) (h4 : ∀ i, FourFree (P i)) :
    ∃ Y, Follows a.rule ρ Y ∧ ∀ i, Travels (P i) Y := by
  obtain ⟨σ,hm,hu,hs⟩ := floor hρ
  obtain ⟨f,hf⟩ := schedule
  obtain ⟨V,hl,he,hg⟩ := chain a hm hu hp h4 f
  let Y := fun i => (V i).col
  have hb (i : ℕ) : i ≤ 40*(V i).len := by have := hl i;omega
  have hc : Follows a.rule ρ Y :=
    ⟨fun i j h => (pow_dvd_pow _ (hb i)).trans (he i j h).2,
     fun i => ((V (40*i)).valid i (by have := hl (40*i);omega)).trans (hs i)⟩
  refine ⟨Y,hc,?_⟩
  intro i r d c e hd ho
  let b : Duty := ⟨i,r,d,c,e,hd,ho⟩
  have visit (m : ℕ) : ∃ z, |z| ≤ 2^700 ∧ z%2=1 ∧
      ∃ (j : ℕ) (y : ℤ), m ≤ j ∧ (2:ℤ)^j ∣ c+e*y-Y j ∧ swath (P i) r d z m m j y := by
    obtain ⟨n,hn,hen⟩ := hf b m
    have hh := hg n
    rw [hen] at hh
    obtain ⟨j,y,z,hj,hu',hz,hz',ho',hw⟩ := hh.2.2
    have hl' := (hb n).trans_lt hj
    have h := (pow_dvd_pow _ hu'.le).trans (he (n+1) j hl').2
    refine ⟨z,hz',ho',j,y,hn.trans hl'.le,?_,weaken hw (hn.trans (hl n)) (hn.trans (hl n))⟩
    rw [hz] at h
    rw [←neg_sub]
    exact dvd_neg.mpr h
  obtain ⟨z,hz,hz',hw⟩ := palette visit
  refine ⟨z,hz,hz',fun J L T => ?_⟩
  obtain ⟨m,hm,j,y,hj,hc',hv⟩ := frequently_atTop.mp hw (J+L+T)
  exact ⟨j,y,by omega,hc',weaken hv (by omega) (by omega)⟩

end Erdos195.Jetty

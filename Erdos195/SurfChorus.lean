import Erdos195.SurfFull

/-! # A single factor carries positive mass through all tail cuts -/

namespace Erdos195.Surf
open Erdos195.Span Shoal Filter Finset

abbrev Chorus := ℤ → ℕ → ℕ → Pattern

def Staged (F : Chorus) := ∀ z L N M, L ≤ M → N ≤ M → ∀ j y, F z M M j y → F z L N j y

def cover (C : ℤ) (F : Chorus) := ∀ L N J,
  (trace (fun j y => ∃ z ∈ keys C, F z L N j y) J).size = 1

def carries (C : ℤ) (F : ℕ → ℕ → Pattern) := ∀ L N J,
  1 ≤ ((keys C).card:ℝ)*(trace (F L N) J).size

variable {C r d z : ℤ} {L N J M : ℕ} {P P' : Pattern} {F : Chorus} {p : Ranking}

theorem trace_mono (h : ∀ j y, P j y → P' j y) (hj : J ≤ M) :
    (trace P M).size ≤ (trace P' J).size := by
  apply Stop.size_mono
  intro i
  apply frac_mono
  rintro x _ ⟨j,h₁,h₂,y,hy,hd⟩
  exact ⟨j,hj.trans h₁,h₂,y,h _ _ hy,hd⟩

private theorem combine (t : cover C F) (L N J : ℕ) :
    1 ≤ ∑ z ∈ keys C, (trace (F z L N) J).size := by
  rw [← t L N J]
  apply ciSup_le
  intro n
  let A (z : ℤ) := (trace (F z L N) J).mark n
  apply le_trans (b := frac n (fun x => ∃ z ∈ keys C, A z x))
  · apply frac_mono
    rintro x _ ⟨j,h₁,h₂,y,⟨z,hz,hy⟩,hd⟩
    exact ⟨z,hz,j,h₁,h₂,y,hy,hd⟩
  exact (frac_ex n (keys C) A).trans (sum_le_sum fun z _ => Stop.share_size _ n)

theorem cover.factor (t : cover C F) (h : Staged F) :
    ∃ z ∈ keys C, carries C (F z) := by
  classical
  by_contra! hbad
  have he (z : ℤ) (hz : z ∈ keys C) : ∃ M : ℕ,
      ((keys C).card:ℝ)*(trace (F z M M) M).size < 1 := by
    have hu := hbad z hz
    unfold carries at hu
    push Not at hu
    obtain ⟨L,N,J,hs⟩ := hu
    exact ⟨L+N+J,lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (trace_mono (h _ _ _ _ (by omega) (by omega)) (by omega)) (by positivity)) hs⟩
  choose! m hm using he
  let k := (keys C).sup m
  have hh (z : ℤ) (hz : z ∈ keys C) :
      ((keys C).card:ℝ)*(trace (F z k k) k).size < 1 := by
    have hk : m z ≤ k := le_sup hz
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (trace_mono (h z _ _ k hk hk) hk) (by positivity)) (hm z hz)
  have hc := combine t k k k
  have hn : (keys C).Nonempty := by
    by_contra! hu
    simp [hu] at hc;linarith
  have hl := sum_lt_sum_of_nonempty hn hh
  rw [←mul_sum,sum_const,nsmul_eq_mul] at hl
  exact hl.not_ge (mul_le_mul_of_nonneg_left hc (by positivity))

theorem staged (p : Ranking) (r d : ℤ) : Staged (Shoal.wakes p Swell.gear r d) := by
  rintro z L N M hl hn j y ⟨hs,hx,ht,hb⟩
  exact ⟨hs,le_trans (by gcongr) hx,hn.trans ht,hb⟩

theorem staged_swath (p : Ranking) (r d : ℤ) : Staged (Swell.swath p r d) := by
  rintro z L N M hl hn j y ⟨hs,hx,ht,hb⟩
  exact ⟨hs,hx.weaken (by positivity) (by gcongr) (by positivity) le_rfl,hn.trans ht,hb⟩

theorem Full.factor (v : Full p C) (r d : ℤ) (hd : 0 < d) :
    ∃ z ∈ keys C, carries C (Swell.swath p r d z) :=
  cover.factor (F := Swell.swath p r d) (v r d hd) (staged_swath _ _ _)

end Erdos195.Surf

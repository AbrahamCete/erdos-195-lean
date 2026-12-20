import Erdos195.HarbourWave

/-!
# An exact critical series for a two-sided enumeration problem

The construction works without any hypothesis on the permutation.
Necessity is for the class with arbitrarily large aligned positive
blocks, not for all enumerations. In fact no member of this class
can solve the four-avoidance problem.
-/

namespace Erdos195.Harbour

open Sieve Ray Island Finset

theorem halving : Summable fun t : ℕ => 1 / (2:ℝ)^t := by
  apply summable_of_sum_range_le (c := 2) (fun _ => by positivity)
  intro n
  have he : ∑ j ∈ range n, 1 / (2:ℝ)^j = 2 - 2 / 2^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ,ih,pow_succ]
      field_simp
      ring
  rw [he]
  exact sub_le_self _ (by positivity)

theorem clip {u : ℕ → ℕ} (h : Summable fun t => 1 / (2:ℝ)^u t) :
    Summable fun t => fee Set.univ (min (u t) t) := by
  refine (h.add halving).of_nonneg_of_le (fun _ => (fee_pos _ _).le) ?_
  intro t
  rcases le_total (u t) t with he | he
  · simp [fee,mask,min_eq_left he]
  · simp [fee,mask,min_eq_right he]

/-- Every shape slot is hit with arbitrarily high multiplicity. -/
theorem Aligned.many {f : ℕ ≃ ℤ} (hf : Aligned f) (A : Angle) (W C : ℕ) :
    Wave f A W C Set.univ id ∧ ∃ c : ℤ, W < c ∧ C < (Third f c).ncard := by
  have hs : Summable fun t => fee Set.univ (id t) := by simpa [fee,mask] using halving
  have h := hf.wave monotone_id (fun _ => le_rfl) hs A W C
  exact ⟨h,h.many (fun _ => le_rfl)⟩

theorem Aligned.four {f : ℕ ≃ ℤ} (hf : Aligned f) : HasMonotoneAP f 4 := by
  obtain ⟨c,_,hc⟩ := (hf.many ⟨5,3,by decide,by decide⟩ 0 0).2
  obtain ⟨b,hb⟩ := (Set.ncard_pos (third_finite _ _)).mp hc
  by_contra hn
  exact (fourFree_iff f).mpr hn _ _ hb.1 hb.2.1 hb.2.2

theorem construct {u : ℕ → ℕ} (hm : Monotone u)
    (hd : ¬Summable fun t => 1 / (2:ℝ)^u t) (T : ℕ) (g : ℕ → ℕ) :
    ∃ (f : ℕ ≃ ℤ) (L U : ℕ → ℕ), Aligned f ∧ Profile u g T f L U ∧
      ∀ c : ℤ, c.natAbs + 2*(Third f c).ncard*spacing u c < 2*rim c := by
  obtain ⟨p⟩ := run ((free_iff u).mpr hd) hm T g
  obtain ⟨f,hf⟩ := p.deck.enumerate
  exact ⟨f,_,_,Run.aligned hf,Run.profile hf,(Run.profile hf).count⟩

/-- Only the positive third terms are tested in the necessity direction.
In the divergent case one can obtain the stronger `construct`. -/
theorem aligned_iff {u : ℕ → ℕ} (hm : Monotone u) :
    (∃ (f : ℕ ≃ ℤ) (C : ℕ), Aligned f ∧ ∀ c : ℤ, 0 < c →
      (Third f c).ncard*2^u c.natAbs.log2 ≤ C*c.natAbs) ↔
      ¬Summable fun t => 1 / (2:ℝ)^u t := by
  constructor
  · rintro ⟨f,C,hf,h⟩ hs
    have hh := hf.wave (hm.min monotone_id) (fun t => min_le_right _ t) (clip hs)
      ⟨5,3,by decide,by decide⟩ 0 C
    obtain ⟨c,hc,hn⟩ := hh.count
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2)
      (min_le_left (u c.natAbs.log2) c.natAbs.log2)
    exact (not_lt.mpr (h c (by simpa using hc))) (hn.trans_le (Nat.mul_le_mul_left _ hl))
  · intro hd
    obtain ⟨f,_,_,hf,hp,_⟩ := construct hm hd 0 (fun _ => 0)
    refine ⟨f,1,hf,?_⟩
    intro c _
    have := hp.cap hm c
    rw [mul_assoc] at this
    omega

end Erdos195.Harbour

import Erdos195.SwellSweep

/-! # Iterated comparison cost for an arbitrary distribution of deficiencies

A pool with a tax of one or more may be completely defective. A solvent
pool has local service and passes its tax to its children on average,
rather than imposing a uniform upper bound on the individual penalties.
-/

namespace Erdos195.Swell
open Erdos195.Span Flare Finset

def Pool : ℕ → Ranking → ℤ → ℝ → Prop
  | 0, p, m, a => 0 ≤ a ∧ (a < 1 → Purse p m)
  | n+1, p, m, a => 0 ≤ a ∧ (a < 1 → Purse p m ∧ Dy m ∧
      ∃ (l : ℤ) (f : ℤ → ℝ), m = Q*l ∧ 0 < l ∧
        (∑ r ∈ row Q, f r) ≤ Q*a ∧
        ∀ r ∈ row Q, ∀ i : ℤ, 0 ≤ i → Pool n (lane p (i*m+r) Q) l (f r))

variable {p : Ranking} {m l i j r t : ℤ} {n : ℕ} {a : ℝ} {f : ℤ → ℝ}

theorem Pool.nonneg (h : Pool n p m a) : 0 ≤ a := by
  cases n <;> rw [Pool] at h <;> exact h.1

theorem Pool.purse (h : Pool n p m a) (ha : a < 1) : Purse p m := by
  cases n <;> rw [Pool] at h
  · exact h.2 ha
  exact (h.2 ha).1

theorem Swap.pass (hs : Swap (stamp p) m t i j r) (hr : r ∈ row Q)
    (hw : m = Q*l) :
    Off (stamp (lane p (i*m+r) Q)) l 0 t ∧ On (stamp (lane p (i*m+r) Q)) l (j-i) t := by
  obtain ⟨hl,hu⟩ := mem_row.mp hr
  have hc := fun z (hz : z ∈ row l) => cell_map (by decide : 0 < Q) hl hu hw hz
  constructor
  · apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨hz,hg⟩ := mem_early.mp hz
    apply hs.1 _ (hc _ hz)
    refine mem_early.mpr ⟨cell_sub _ _ _ (hc _ hz),?_⟩
    unfold stamp lane at *
    rwa [show i*m+(Q*z+r)=i*m+r+Q*(0*l+z) by ring]
  apply Subset.antisymm (early_sub _ _ _ _)
  intro z hz
  have hg := (mem_early.mp (hs.2 (hc _ hz))).2
  refine mem_early.mpr ⟨hz,?_⟩
  unfold stamp lane at *
  rwa [show i*m+r+Q*((j-i)*l+z)=j*m+(Q*z+r) by rw [hw];ring]

theorem Pool.cost (h : Pool n p m a) (hi : 0 ≤ i)
    (ho : Off (stamp p) m 0 t) (he : On (stamp p) m i t) :
    factor^n*credit a^2 ≤ i := by
  induction n generalizing p m a i t with
  | zero =>
    rw [Pool] at h
    by_cases ha : a < 1
    · have h₀ : (1:ℝ) ≤ i := by
        exact_mod_cast (show (1:ℤ) ≤ start by decide).trans ((h.2 ha).slow hi ho he)
      refine le_trans ?_ h₀
      rw [pow_zero,one_mul,credit,max_eq_left (by linarith : 0 ≤ 1-a)]
      have := h.1
      nlinarith
    · rw [credit,max_eq_right (by linarith : 1-a ≤ 0),zero_pow (by decide : 2 ≠ 0),mul_zero]
      exact_mod_cast hi
  | succ n ih =>
    by_cases ha : a < 1
    · rw [Pool] at h
      obtain ⟨u,hw,l,f,hm,hl,hh,hc⟩ := h.2 ha
      have hs : Charge (stamp p) m (factor^n) f := by
        intro r hr b e v hb he hs
        obtain ⟨ho,he'⟩ := Swap.pass (p := p) hs hr hm
        have h₁ := ih (hc r hr b hb) (sub_nonneg.mpr he) ho he'
        rwa [Int.cast_sub] at h₁
      rw [pow_succ',mul_assoc]
      exact hs.improve (pow_pos factor_pos _) ha hh u.sweep (u.arch hw hi)
        hm hl (u.slow hi ho he) ho he
    · rw [credit,max_eq_right (by linarith : 1-a ≤ 0),zero_pow (by decide : 2 ≠ 0),mul_zero]
      exact_mod_cast hi

theorem Pool.paid (h : Pool (n+1) p m a) (ha : a < 1) :
    ∃ (l : ℤ) (f : ℤ → ℝ), m = Q*l ∧ 0 < l ∧ (∀ r ∈ row Q, 0 ≤ f r) ∧
      (∑ r ∈ row Q, f r) ≤ Q*a ∧ Charge (stamp p) m (factor^n) f := by
  rw [Pool] at h
  obtain ⟨_,_,l,f,hm,hl,hf,hc⟩ := h.2 ha
  refine ⟨l,f,hm,hl,fun r hr => (hc r hr 0 le_rfl).nonneg,hf,?_⟩
  intro r hr i j t hi hj hs
  obtain ⟨ho,he⟩ := Swap.pass (p := p) hs hr hm
  have hh := (hc r hr i hi).cost (sub_nonneg.mpr hj) ho he
  rwa [Int.cast_sub] at hh

end Erdos195.Swell

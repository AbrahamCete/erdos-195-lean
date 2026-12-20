import Erdos195.Fine

/-!
# A common direction on a whole arithmetic subgrid

Failure in a direction is witnessed in a single residue class. As
a result any prescribed progression contains a subprogression where
the sign is uniform even under arbitrary affinely nested restrictions.
-/

namespace Erdos195

def NearAt (p : Ranking) (s r : ℤ) := ∀ d : ℤ, 0 < d → ∀ K B n : ℕ,
  ∃ x t : ℤ, d ∣ x-r ∧ d ∣ t ∧ 0 < s*t ∧ (B:ℤ) < s*x ∧
    2*(K:ℤ)*(s*t) ≤ s*x ∧ (2*(s*t))^(2*K) ≤ (s*x)^(K+1) ∧
    n ≤ p (x+2*t) ∧ p (x+2*t) < p (x+t) ∧ p (x+t) < p x

/-- Inside every arithmetic progression one can choose an entire
subprogression, not just a point, where a single sign works. -/
theorem near_subgrid {p : Ranking} (hp : Function.Injective p) (h : FourFree p)
    (r e : ℤ) (he : 0 < e) :
    ∃ a q s : ℤ, e ∣ a-r ∧ e ∣ q ∧ 0 < q ∧ (s = 1 ∨ s = -1) ∧
      ∀ b : ℤ, q ∣ b-a → NearAt p s b := by
  by_cases hh : ∀ b : ℤ, e ∣ b-r → NearAt p 1 b
  · exact ⟨r,e,1,by simp,dvd_refl _,he,.inl rfl,hh⟩
  push Not at hh
  obtain ⟨a,ha,hn⟩ := hh
  unfold NearAt at hn
  push Not at hn
  obtain ⟨d,hd,K,B,n,hs⟩ := hn
  refine ⟨a,d*e,-1,ha,dvd_mul_left _ _,mul_pos hd he,.inr rfl,fun b hb => ?_⟩
  obtain ⟨s,hsg,hb'⟩ := near_ray hp h b
  rcases hsg with rfl | rfl
  · obtain ⟨x,t,hx,ht,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hb' d hd K B n
    have hu : d ∣ x-a := by
      rw [show x-a = (x-b)+(b-a) by omega]
      obtain ⟨i,hi⟩ := hx
      obtain ⟨j,hj⟩ := hb
      exact ⟨i+e*j,by rw [hi,hj]; ring⟩
    exact False.elim ((not_le_of_gt h₇) (hs x t hu ht h₁ h₂ h₃ h₄ h₅ h₆))
  · exact hb'

/-- The disjunction in permutation language. The inward triples in
the second alternative can be made arbitrarily late, and lie in any
chosen subprogression of the returned grid. -/
theorem near_dichotomy (f : ℕ ≃ ℤ) :
    HasMonotoneAP f 4 ∨ ∀ r e : ℤ, 0 < e →
      ∃ a q s : ℤ, e ∣ a-r ∧ e ∣ q ∧ 0 < q ∧ (s = 1 ∨ s = -1) ∧
        ∀ b : ℤ, q ∣ b-a → NearAt f.symm s b :=
  or_iff_not_imp_left.mpr fun h => near_subgrid f.symm.injective ((fourFree_iff f).mpr h)

end Erdos195

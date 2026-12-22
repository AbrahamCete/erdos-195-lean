import Erdos195.HelmLeap

/-! # A common rank barrier across all 3/2 columns -/

namespace Erdos195.Helm
open Erdos195.Keel Erdos195.Mast Erdos195.RayMerge

variable {A : Ray} {M m T W V : ℕ}

theorem barrier (f : Far M 1 A) (p : 0 < M) (wide : 2*M*M*2^m < 3^m)
    (ht : W < T) :
    ∃ V, ∀ t : ℕ, T ≤ t → t ≤ T+W → ∃ i : Fin m, Leap A m V i t := by
  let Z := M*(2*2^m*(T+W))
  have tp : 0 < T := by omega
  have zp : 0 < Z := by unfold Z;positivity
  refine ⟨A Z,fun t h e => ?_⟩
  have tp' := tp.trans_le h
  apply leap
  · rw [point_first]
    exact f (by change 0<_;positivity) (by unfold Z;gcongr)
  rw [point_last]
  apply le_of_lt
  apply f zp
  calc
    M*Z ≤ M*(M*(2*2^m*(2*t))) := by unfold Z;gcongr;omega
    _ = 2*(2*M*M*2^m)*t := by ring
    _ ≤ 2*3^m*t := by gcongr

theorem stripe (v : ∀ t : ℕ, T ≤ t → t ≤ T+W → ∃ i : Fin m, Leap A m V i t)
    (hm : 0 < m)
    (col : ∀ F : ℕ → Fin m, ∃ a d : ℕ, ∃ c : Fin m, 0 < d ∧ d ≤ W ∧
      ∀ i : ℕ, i < 11 → a+d*i < W ∧ F (a+d*i) = c) :
    ∃ b d i : ℕ, T ≤ b ∧ 0 < d ∧ d ≤ W ∧ i < m ∧
      ∀ j : ℕ, j < 11 → b+d*j ≤ T+W ∧ Leap A m V i (b+d*j) := by
  classical
  have u (x : ℕ) : ∃ i : Fin m, x < W → Leap A m V i (T+x) := by
    by_cases h : x < W
    · obtain ⟨i,p⟩ := v (T+x) (by omega) (by omega)
      exact ⟨i,fun _ => p⟩
    exact ⟨⟨0,hm⟩,fun e => False.elim (h e)⟩
  choose F c using u
  obtain ⟨b,d,i,p,q,k⟩ := col F
  refine ⟨T+b,d,i,by omega,p,q,i.isLt,fun j h => ?_⟩
  obtain ⟨w,z⟩ := k j h
  have r := c _ w
  rw [z] at r
  exact ⟨by omega,by rwa [add_assoc]⟩

end Erdos195.Helm

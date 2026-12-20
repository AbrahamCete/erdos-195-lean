import Erdos195.PaletteShape

/-!
# Sharp number of priority levels for the two finite tests

No claim of sharpness for actual four-free permutations of the integers
is made: existence of any such permutation would settle Erdős #195.
-/

namespace Erdos195.Palette

variable {p : Ranking} {f : ℤ → ℕ} {k n : ℕ}

theorem finite_iff (hp : Period (modulus k n) f) :
    Stair k f ↔ (∃ t, Period (modulus k n) t ∧ Controls f t) ∧ NoFork f := by
  rw [stair_iff,test_iff hp]

theorem Cone.count (g : Cone f p (modulus k n)) (hi : Function.Injective p)
    (h4 : FourFree p) (hp : Period (modulus k n) f) :
    ∃ S : Finset ℕ, S.card ≤ k+1 ∧ ∀ x, f x ∈ S :=
  (g.stair hi h4 hp).count

private theorem scale (k v : ℕ) :
    ∃ f, Stair k f ∧ (∀ x, v ≤ f x) ∧ ∀ a : ℕ, v ≤ a → a ≤ v+k → ∃ x, f x = a := by
  induction k generalizing v with
  | zero =>
    exact ⟨fun _ => v,.tip (.flat (le_refl v) (fun _ => rfl)),fun _ => le_rfl,
      fun a _ _ => ⟨0,show v = a by omega⟩⟩
  | succ k ih =>
    obtain ⟨g,hg,hb,he⟩ := ih (v+1)
    let f (x : ℤ) := if x%2 = 0 then v else g (x/2)
    have h₀ (x : ℤ) : part 0 f x = v := by simp [part,f]
    have h₁ : part 1 f = g := by
      funext x
      simp only [part,f,Nat.cast_one,ite_eq_right (show (2*x+1)%2 ≠ 0 by omega),
        show (2*x+1)/2 = x by omega]
    have hw : Stair k (part 1 f) := h₁.symm ▸ hg
    refine ⟨f,.step (j := 0) (i := 1) rfl ?_ (fun x y => (h₀ x).trans (h₀ y).symm) hw,?_,?_⟩
    · intro x y
      rw [h₀,h₁]
      exact (Nat.le_succ v).trans (hb y)
    · intro x
      unfold f
      split
      · exact le_rfl
      exact (Nat.le_succ v).trans (hb _)
    intro a ha ha'
    by_cases h : v = a
    · exact ⟨0,by simp [f,h]⟩
    obtain ⟨x,hx⟩ := he a (by omega) (by omega)
    exact ⟨2*x+(1:ℕ),show part 1 f x = a by rwa [h₁]⟩

theorem sharp_tests (k n : ℕ) :
    ∃ f, Period (modulus k n) f ∧ (∃ t, Period (modulus k n) t ∧ Controls f t) ∧
      NoFork f ∧ ∀ a ≤ k, ∃ x, f x = a := by
  obtain ⟨f,hf,_,he⟩ := scale k 0
  have hp : Period (modulus k n) f := by
    rintro x y ⟨z,hz⟩
    apply (stair_iff.mp hf).1.period
    exact ⟨(2*n+1)*z,by unfold modulus at hz; rwa [← mul_assoc]⟩
  exact ⟨f,hp,((finite_iff hp).mp hf).1,(stair_iff.mp hf).2,
    fun a ha => he a (Nat.zero_le _) (by omega)⟩

end Erdos195.Palette

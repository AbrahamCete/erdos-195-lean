import Erdos195.StretchFree

/-!
# Balanced ternary caps

Every finite front of the survivor construction is a ternary cap.
A useful extra freedom: representatives can be moved by arbitrary
multiples of 3^k, independently, before the free ordering is chosen.
-/

namespace Erdos195.Stretch.Tree

def Miss (X : Set ℤ) (n : ℕ) := ∀ r : ℤ, ∃ j : ℤ,
  ∀ x ∈ X, x%3^n = r → x/3^n%3 ≠ j%3

theorem lift {X : Set ℤ} {n : ℕ} (h : Miss X n) : Miss (up '' X) (n+1) := by
  intro r
  obtain ⟨j,hj⟩ := h (down r % 3^n)
  refine ⟨2*(j-down r/3^n),?_⟩
  rintro _ ⟨x,hx,rfl⟩ he
  let v := up x/3^(n+1)
  have he' : up x = r+3^(n+1)*v := by
    rw [← he]; exact (Int.emod_add_mul_ediv _ _).symm
  have hd : x = down r+3^n*(2*v) := by
    calc
      x = down (r+3^(n+1)*v) := by rw [← he',down_up]
      _ = down r+3^n*(2*v) := by
        rw [pow_succ',mul_assoc, mul_left_comm (3^n) 2]
        unfold down
        omega
  have hr : x%3^n = down r%3^n := by rw [hd,Int.add_mul_emod_self_left]
  have hq : x/3^n = down r/3^n+2*v := by
    rw [hd,Int.add_mul_ediv_left _ _ (by positivity)]
  have hn := hj x hx hr
  rw [hq] at hn
  change v%3 ≠ _
  omega

theorem early {k n : ℕ} (hn : n < k) : Miss (Set.range (spread k)) n := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    cases n with
    | zero =>
      intro r
      refine ⟨2,?_⟩
      rintro _ ⟨x,rfl⟩ _
      simpa [spread] using up_keep (spread k x)
    | succ n =>
      intro r
      obtain ⟨j,hj⟩ := lift (ih (n := n) (by omega)) r
      refine ⟨j,?_⟩
      rintro _ ⟨x,rfl⟩ he
      exact hj _ ⟨_,⟨x,rfl⟩,rfl⟩ he

theorem separated {k : ℕ} {X : Set ℤ} (hs : X ⊆ Set.range (spread k))
    (hi : Set.InjOn (fun x : ℤ => x%3^k) X) : Capped X := by
  intro n r
  by_cases hn : n < k
  · obtain ⟨j,hj⟩ := early hn r
    exact ⟨j,fun x hx he => hj x (hs hx) he⟩
  by_cases ha : ∃ a ∈ X, a%3^n = r
  · obtain ⟨a,ha,hr⟩ := ha
    refine ⟨a/3^n+1,?_⟩
    intro x hx he
    have h : x = a := by
      apply hi hx ha
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.dvd_iff_emod_eq_zero.mp
      apply dvd_trans (pow_dvd_pow _ (show k ≤ n by omega))
      exact Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
        (he.trans hr.symm))
    rw [h]
    omega
  · exact ⟨0,fun x hx hr => (ha ⟨x,hx,hr⟩).elim⟩

/-- The balanced front is one instance of a simultaneous family
of independent ternary translates. -/
theorem translates (k : ℕ) (g : ℤ → ℤ) :
    Capped {x | ∃ i : ℤ, 0 ≤ i ∧ i < 2^k ∧ x = spread k i + 3^k*g i} := by
  refine separated (k := k) ?_ ?_
  · rintro _ ⟨i,_,_,rfl⟩
    exact ⟨i+2^k*g i,Stretch.period _ _ _⟩
  · rintro _ ⟨i,hi,hu,rfl⟩ _ ⟨j,hj,hv,rfl⟩ he
    simp only [Int.add_mul_emod_self_left] at he
    have eq (a : ℤ) (h : 0 ≤ a) (l : a < 2^k) : spread k a%3^k = spread k a :=
      Int.emod_eq_of_lt (by simpa using (mono k).monotone h) (by simpa using mono k l)
    rw [eq i hi hu,eq j hj hv] at he
    rw [(mono k).injective he]

end Erdos195.Stretch.Tree

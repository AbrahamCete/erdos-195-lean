import Erdos195.StretchFront

/-!
# Long gaps between spatially local minima

The radius is the maximum distance between successive survivors.
The interval length is 3^k. In particular it outgrows any fixed
multiple of the square of the radius.
-/

namespace Erdos195.Stretch

def Initial (R : RelationZ) (r x : ℤ) := ∀ y, x-r ≤ y → y < x → R x y
def Valley (R : RelationZ) (r x : ℤ) := ∀ y, x-r ≤ y → y ≤ x+r → x ≠ y → R x y

theorem lower (k : ℕ) :
    ∃ R : RelationZ, Line R ∧ Safe 0 R ∧
      ∀ x : ℤ, 0 < x → x ≤ 3^k → ¬ Initial R (gap k) x := by
  let S : RelationZ := fun i j => i < j
  have hs : Line S := ⟨fun h => lt_asymm h,fun h h' => lt_trans h h',
    fun h => lt_or_gt_of_ne h⟩
  obtain ⟨hl,ha,hw,hf⟩ := universal hs k
  refine ⟨_,hl,ha,?_⟩
  intro x hx ht h
  obtain ⟨i,hi,hu⟩ : ∃ i : ℤ, 0 ≤ i ∧ spread k i < x ∧ x - spread k i ≤ gap k := by
    obtain ⟨i,hi,hu⟩ := predecessor k x
    by_cases hn : 0 ≤ i
    · exact ⟨i,hn,hi,hu⟩
    · have h' := (mono k) (show i < 0 by omega)
      rw [zero] at h'
      exact ⟨0,le_rfl,by rw [zero]; omega,by rw [zero]; omega⟩
  have hj : i < 2^k := (mono k).lt_iff_lt.mp (by rw [end_point]; omega)
  apply hl.asymm (h (spread k i) (by omega) hu.1)
  by_cases he : ∃ j : ℤ, 0 ≤ j ∧ j < 2^k ∧ spread k j = x
  · obtain ⟨j,hj₁,hj₂,rfl⟩ := he
    apply (hw i j (by rw [Int.ediv_eq_zero_of_lt hi hj,Int.ediv_eq_zero_of_lt hj₁ hj₂])).mpr
    exact (mono k).lt_iff_lt.mp hu.1
  · exact hf _ hi hj x (fun j hj₁ hj₂ hj₃ => he ⟨j,hj₁,hj₂,hj₃⟩)

/-- The elementary estimate (1+1/b)^k ≥ 1+k/b without division. -/
theorem power_bound {b c : ℤ} (hb : 0 < b) (h : b < c) (k : ℕ) :
    (b+k)*b^k ≤ b*c^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    calc
      _ = ((b+k+1)*b)*b^k := by ring
      _ ≤ ((b+k)*(b+1))*b^k := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [show (b+k)*(b+1) = (b+k+1)*b+k by ring]
        omega
      _ = ((b+k)*b^k)*(b+1) := by ring
      _ ≤ (b*c^k)*c := by
        have hc : 0 < c := by omega
        exact mul_le_mul ih (by omega) (by positivity) (by positivity)
      _ = _ := by ring

/-- All rational exponents q/p below log(3)/log(3/2) hold
simultaneously. The factor A can be arbitrarily large. -/
theorem beyond {p q : ℕ} (h : (3:ℤ)^q < 2^q*3^p) (A : ℕ) :
    ∃ k : ℕ, (A:ℤ)*gap k^q < (3^k)^p := by
  let k := A * 2^q * 3^q
  have hk : (k:ℤ) = A*(2:ℤ)^q*3^q := by simp [k]
  have hb : (0:ℤ) < 3^q := by positivity
  have he : (A:ℤ)*2^q*(3^q)^k < (2^q*3^p)^k := by
    apply lt_of_mul_lt_mul_left _ (le_of_lt hb)
    calc
      _ = (k:ℤ)*(3^q)^k := by rw [hk]; ring
      _ < (3^q+(k:ℤ))*(3^q)^k := by gcongr; omega
      _ ≤ _ := power_bound hb h k
  have hg := positive k
  have hx : (2:ℤ)^k*gap k ≤ 2*3^k :=
    le_trans (by gcongr; omega) (price k)
  refine ⟨k,lt_of_mul_lt_mul_left ?_ (show (0:ℤ) ≤ (2^k)^q by positivity)⟩
  calc
    _ = (A:ℤ)*(2^k*gap k)^q := by ring
    _ ≤ A*(2*3^k)^q := by gcongr
    _ = (A:ℤ)*2^q*(3^q)^k := by ring
    _ < (2^q*3^p)^k := he
    _ = _ := by ring

/-- No quadratic-length window suffices to force a local minimum
at every radius. -/
theorem superquadratic (A : ℕ) :
    ∃ r n : ℤ, 0 < r ∧ A*r^2 < n ∧
      ∃ R : RelationZ, Line R ∧ Safe 0 R ∧ ∀ x : ℤ, 0 < x → x ≤ n → ¬ Valley R r x := by
  obtain ⟨k,hk⟩ := beyond (p := 1) (q := 2) (by decide) A
  obtain ⟨R,hl,ha,hv⟩ := lower k
  rw [pow_one] at hk
  exact ⟨gap k,3^k,positive k,hk,R,hl,ha,fun x hx hu h =>
    hv x hx hu (fun y hy hy' => h y hy (by have := positive k; omega) (by omega))⟩

end Erdos195.Stretch

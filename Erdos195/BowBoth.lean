import Erdos195.BowMark

/-! # A harmonic law for both local words, with no Clean assumption -/

namespace Erdos195.Bow
open Erdos195.Cable Erdos195.RayMerge Finset

variable {A B : Ray} {k d a : ℕ}

def Rich (A B : Ray) (k y : ℕ) := Heavy (Mark A B k y)

theorem mesh (i : Function.Injective A) (j : Function.Injective B) (h : NoCross A B)
    (p : 0 < k) (v : k ≤ 2) (l : a < d) :
    ∃ r : Fin (k+1), ∀ b : ℕ, b % (k+1) = r.val →
      Heavy (fun t => d ∣ t ∧ Mark A B k (a+d*b) t) := by
  obtain ⟨r,q⟩ := whole_mesh p v i l
  refine ⟨r,fun b e => ?_⟩
  obtain ⟨L,u⟩ := late i j (a+d*b)
  refine ((q b e).late L).mono ?_
  rintro t ⟨w,z,g⟩
  obtain ⟨s,tb,c⟩ := u t w
  exact ⟨z,read i h s tb c p v g⟩

theorem porous (i : Function.Injective A) (j : Function.Injective B) (h : NoCross A B)
    (p : 0 < k) (v : k ≤ 2) : Porous k (Rich A B k) := by
  intro d a l
  obtain ⟨r,q⟩ := mesh i j h p v l
  exact ⟨r,fun b e => (q b e).mono fun _ f => f.2⟩

/-- At most one vertex on B misses the harmonic peak law on A. -/
theorem peaks (i : Function.Injective A) (j : Function.Injective B) (h : NoCross A B)
    {x y : ℕ} (a : ¬ Rich A B 1 x) (b : ¬ Rich A B 1 y) : x = y :=
  (porous i j h (by decide : 0 < 1) (by decide)).unique a b

/-- The vertices missing the direct 2+2 harmonic valley law occupy at
most 2^m residues modulo 3^m, simultaneously over the entire ray. -/
theorem valleys (i : Function.Injective A) (j : Function.Injective B) (h : NoCross A B)
    (m : ℕ) : ∃ S : Finset ℕ, S.card ≤ 2^m ∧
      ∀ y : ℕ, ¬ Rich A B 2 y → y % (3^m) ∈ S :=
  (porous i j h (by decide : 0 < 2) (by decide)).cover m

/-- Inside any prescribed progression of exterior indices, there is a
whole progression of ratio six with both series divergent. Steps in
both conclusions can be required to use the original mesh. -/
theorem both (i : Function.Injective A) (j : Function.Injective B) (h : NoCross A B)
    (l : a < d) :
    ∃ r : ℕ, r < 6 ∧ ∀ b : ℕ, ∀ k : ℕ, 0 < k → k ≤ 2 →
      Heavy (fun t => d ∣ t ∧ Mark A B k (a+d*(r+6*b)) t) := by
  obtain ⟨r,q⟩ := mesh i j h (by decide : 0 < 1) (by decide) l
  obtain ⟨s,u⟩ := mesh i j h (by decide : 0 < 2) (by decide) l
  have v : ∃ a : ℕ, a < 6 ∧ a%2=r.val ∧ a%3=s.val := by
    fin_cases r <;> fin_cases s <;> norm_num <;> decide
  obtain ⟨z,b,e,f⟩ := v
  refine ⟨z,b,fun t k p w => ?_⟩
  interval_cases k
  · exact q _ (by omega)
  exact u _ (by omega)

end Erdos195.Bow

import Erdos195.ShoalLattice

/-! # One factor fills a whole cylinder, including every subcylinder -/

namespace Erdos195.Shoal
open Finset

variable {J Q R b h n m : ℕ} {u V F Γ : ℕ → ℕ} {p : Ranking} {r a c d z : ℤ}

theorem Fleet.up (t : Fleet p Γ V a (d*2^m) z)
    (hg : Gentle V) (hw : Monotone Γ) (ha : d ∣ a-r) : Fleet p Γ V r d z := by
  obtain ⟨e,he⟩ := ha
  obtain ⟨D,hD⟩ := hg.2 m
  intro L N
  apply (t (L*D) N).lift (m := m) (fun j => hw (by omega))
  intro j
  apply sites_map (fun y => e+2^m*y)
  · intro y y' hy
    rw [show e+2^m*y-(e+2^m*y')=2^m*(y-y') by ring,
      Nat.add_comm,pow_add] at hy
    exact Int.dvd_of_mul_dvd_mul_left (by positivity) hy
  intro y hy
  unfold wakes
  dsimp only
  rw [show r+d*(e+2^m*y)=a+d*2^m*y by linarith,
    show d*(z*2^(j+m))=d*2^m*(z*2^j) by rw [pow_add];ring]
  refine ⟨hy.1,le_trans ?_ hy.2.1,hy.2.2⟩
  have hv : (V (j+m):ℤ) ≤ D*(V j:ℤ) := by exact_mod_cast hD j
  rw [Nat.cast_mul,mul_assoc (L:ℤ) D]
  gcongr

def Pool (p : Ranking) (Γ V : ℕ → ℕ) (r d z : ℤ) :=
  ∀ (a : ℤ) (i : ℕ), d ∣ a-r → Fleet p Γ V a (d*2^i) z

theorem Pool.base (t : Pool p Γ V r d z) : Fleet p Γ V r d z := by
  simpa only [pow_zero,mul_one] using t r 0 (by simp)

private theorem inherit (ha : d ∣ a-r) (hc : d*2^m ∣ c-a) : d ∣ c-r := by
  rw [show c-r=c-a+(a-r) by ring]
  exact dvd_add ((dvd_mul_right _ _).trans hc) ha

theorem localize (S : Finset ℤ) (r d : ℤ) (hg : Gentle V) (hw : Monotone Γ)
    (all : ∀ (a : ℤ) (i : ℕ), d ∣ a-r → ∃ z ∈ S, Fleet p Γ V a (d*2^i) z) :
    ∃ (z a : ℤ) (i : ℕ), z ∈ S ∧ d ∣ a-r ∧ Pool p Γ V a (d*2^i) z := by
  induction S using Finset.induction_on generalizing r d with
  | empty => obtain ⟨z,hz,_⟩ := all r 0 (by simp);simp at hz
  | @insert z S _ ih =>
    by_cases hz : Pool p Γ V r d z
    · exact ⟨z,r,0,mem_insert_self _ _,by simp,by simpa using hz⟩
    unfold Pool at hz
    push Not at hz
    obtain ⟨a,i,ha,hf⟩ := hz
    have hh (c : ℤ) (m : ℕ) (hc : d*2^i ∣ c-a) :
        ∃ y ∈ S, Fleet p Γ V c (d*2^i*2^m) y := by
      obtain ⟨y,hy,hv⟩ := all c (i+m) (inherit ha hc)
      rw [pow_add,←mul_assoc] at hv
      refine ⟨y,(mem_insert.mp hy).resolve_left ?_,hv⟩
      rintro rfl
      exact hf (hv.up hg hw hc)
    obtain ⟨y,c,m,hy,hc,ht⟩ := ih a (d*2^i) hh
    exact ⟨y,c,i+m,mem_insert_of_mem hy,inherit ha hc,by rw [pow_add,←mul_assoc];exact ht⟩

/-- A common finite alphabet works on every lattice, with a choice
of factor allowed separately on each one. -/
def Uniform (Γ V : ℕ → ℕ) (C : ℤ) := ∀ p : Ranking, Function.Injective p → FourFree p →
  ∀ r d : ℤ, 0 < d → ∃ z : ℤ, |z| ≤ C ∧ z%2 = 1 ∧ Fleet p Γ V r d z

theorem Uniform.cylinder {C : ℤ} (w : Uniform Γ V C) (hg : Gentle V) (hw : Monotone Γ)
    (hp : Function.Injective p) (h4 : FourFree p) (r d : ℤ) (hd : 0 < d) :
    ∃ (z a : ℤ) (i : ℕ), |z| ≤ C ∧ z%2 = 1 ∧ d ∣ a-r ∧ Pool p Γ V a (d*2^i) z := by
  let S := (Icc (-C) C).filter fun z => z%2=1
  have he (a : ℤ) (i : ℕ) (_ : d ∣ a-r) :
      ∃ z ∈ S, Fleet p Γ V a (d*2^i) z := by
    obtain ⟨z,hz,ho,ht⟩ := w p hp h4 a (d*2^i) (by positivity)
    exact ⟨z,mem_filter.mpr ⟨mem_Icc.mpr (abs_le.mp hz),ho⟩,ht⟩
  obtain ⟨z,a,i,hz,h₁,h₂⟩ := localize S r d hg hw he
  obtain ⟨hz,ho⟩ := mem_filter.mp hz
  exact ⟨z,a,i,abs_le.mpr (mem_Icc.mp hz),ho,h₁,h₂⟩

theorem Mint.cylinder (v : Mint J Q R b h u F Γ) (hs : Slow Γ J)
    (hp : Function.Injective p) (h4 : FourFree p) (r d : ℤ) (hd : 0 < d) :
    ∃ (z a : ℤ) (i : ℕ), |z| ≤ 2^h ∧ z%2 = 1 ∧ d ∣ a-r ∧
      Pool p Γ (aperture J F) a (d*2^i) z := by
  exact Uniform.cylinder (Γ := Γ) (V := aperture J F) (C := 2^h)
    (fun _ => v.lattice hs) v.road.gentle hs.mono hp h4 r d hd

end Erdos195.Shoal

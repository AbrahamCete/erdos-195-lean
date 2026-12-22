import Erdos195.JettyFixed
import Erdos195.ReefPath

/-! # Fusing independent requests without exceeding any prefix budget -/

namespace Erdos195.Jetty
open Filter Swell Reef

structure Duty where
  index : ℕ
  r : ℤ
  d : ℤ
  c : ℤ
  e : ℤ
  pos : 0 < d
  odd : Odd e

theorem schedule : ∃ f : ℕ → Duty, ∀ b : Duty, ∀ m : ℕ, ∃ n ≥ m, f n = b := by
  let _ : Nonempty Duty := ⟨0,0,1,0,1,by decide,odd_one⟩
  let _ : Countable Duty :=
    Function.Injective.countable (f := fun b : Duty => (b.index,b.r,b.d,b.c,b.e)) (by
      rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
      rfl)
  obtain ⟨g,hg⟩ := exists_surjective_nat Duty
  refine ⟨fun n => g n.unpair.1,fun b m => ?_⟩
  obtain ⟨i,rfl⟩ := hg b
  exact ⟨Nat.pair i m,Nat.right_le_pair _ _,by simp⟩

variable {a : Code} {P : ℕ → Ranking} {ρ : ℕ → ℕ}

def Through (a : Code) (P : ℕ → Ranking) (b : Duty) (v w : Prefix a.rule ρ) :=
  v.Ext w ∧ v.len < w.len ∧
  ∃ (j : ℕ) (y z : ℤ), 40*v.len < j ∧ j < 40*w.len ∧ w.col = b.c+b.e*y ∧
    |z| ≤ 2^700 ∧ z%2 = 1 ∧ swath (P b.index) b.r b.d z v.len v.len j y

theorem advance (a : Code) (hm : Monotone ρ) (hu : Tendsto ρ atTop atTop)
    (hp : ∀ i, Function.Injective (P i)) (h4 : ∀ i, FourFree (P i))
    (b : Duty) (v : Prefix a.rule ρ) : ∃ w, Through a P b v w := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (tendsto_atTop.mp hu (a.rule.misses v.len v.col + Jetty.credit + 1))
  obtain ⟨u,he,hk,hl⟩ := v.prolong hm (K+v.len)
  obtain ⟨j,y,z,hj,hy,hz,ho,hc,hw⟩ := extend a (hp _) (h4 _) b.r b.pos b.c b.odd
    u.len u.col v.len v.len
  have hh := (a.rule.count (j/40) (b.c+b.e*y)).1
  have hm' : ∀ i ≤ j/40+1, a.rule.misses i (b.c+b.e*y) ≤ ρ i := by
    intro i hi
    by_cases h : i ≤ u.len
    · rw [a.rule.same ((pow_dvd_pow _ (Nat.mul_le_mul_left 40 h)).trans hy)]
      exact u.valid i h
    exact (a.rule.mono _ hi).trans (by have := hK i (by omega);omega)
  have hg := (pow_dvd_pow (2:ℤ) (Nat.mul_le_mul_left 40 he.1)).trans hy
  have hf : (2:ℤ)^(40*v.len) ∣ b.c+b.e*y-v.col := by
    rw [show b.c+b.e*y-v.col=b.c+b.e*y-u.col+(u.col-v.col) by ring]
    exact dvd_add hg he.2
  exact ⟨⟨j/40+1,b.c+b.e*y,hm'⟩,⟨by change _ ≤ j/40+1;omega,hf⟩,by change _ < j/40+1;omega,
    j,y,z,by omega,by change j < 40*(j/40+1);omega,rfl,hz,ho,hw⟩

end Erdos195.Jetty

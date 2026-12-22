import Erdos195.ReefDigits

/-! # Extending a good prefix past an arbitrary horizon -/

namespace Erdos195.Reef
open Filter

variable {N : ℕ} {a : Rule N} {ρ : ℕ → ℕ} {p : Ranking} {r d : ℤ}

structure Prefix {N : ℕ} (a : Rule N) (ρ : ℕ → ℕ) where
  len : ℕ
  col : ℤ
  valid : ∀ i, i ≤ len → a.misses i col ≤ ρ i

namespace Prefix
variable (v : Prefix a ρ)

def root (a : Rule N) (ρ : ℕ → ℕ) : Prefix a ρ :=
  ⟨0,0,by intro i hi;have : i=0 := (by omega);simp [this,Rule.misses]⟩

def Ext (w : Prefix a ρ) := v.len ≤ w.len ∧ (2:ℤ)^(N*v.len) ∣ w.col-v.col

theorem prolong (hm : Monotone ρ) (K : ℕ) :
    ∃ w : Prefix a ρ, v.Ext w ∧ K < w.len ∧ a.misses w.len w.col ≤ a.misses v.len v.col := by
  obtain ⟨b,hb,hc⟩ := a.guide.extend (dvd_mul_right N v.len) v.col (K+1)
  let m := v.len+(K+1)
  have he : a.misses m b ≤ a.misses v.len v.col := by
    rw [←Nat.mul_add] at hc
    change a.cost (N*m) b ≤ a.cost (N*v.len) v.col at hc
    rw [a.atBlock,a.atBlock] at hc
    exact le_of_mul_le_mul_left hc (by have := a.size;omega)
  have hh : ∀ i, i ≤ m → a.misses i b ≤ ρ i := by
    intro i hi
    rcases le_total i v.len with h|h
    · rw [a.same ((pow_dvd_pow _ (Nat.mul_le_mul_left N h)).trans hb)]
      exact v.valid i h
    exact (a.mono _ hi).trans (he.trans ((v.valid _ le_rfl).trans (hm h)))
  exact ⟨⟨m,b,hh⟩,⟨by change _ ≤ m;unfold m;omega,hb⟩,by change K < m;unfold m;omega,he⟩

/-- A new turn costs at most 149 completed blocks and one partly
specified final block. The price is independent of the past. -/
theorem fee {j : ℕ} {y : ℤ}
    (hc : a.guide.cost j y ≤ a.guide.cost (N*v.len) v.col + credit N) :
    a.misses (j/N+1) y ≤ a.misses v.len v.col + 150 := by
  change N*a.misses (j/N) y+j%N ≤ a.cost (N*v.len) v.col + credit N at hc
  rw [a.atBlock] at hc
  unfold credit allowance Guide.cap at hc
  have hh := (a.count (j/N) y).1
  by_contra! h
  have he := Nat.mul_le_mul_left N (show a.misses v.len v.col + 150 ≤ a.misses (j/N) y by omega)
  rw [mul_add] at he
  have := a.size
  omega

def Link (p : Ranking) (r d : ℤ) (w : Prefix a ρ) :=
  v.Ext w ∧ v.len < w.len ∧ ∃ j z, N*v.len < j ∧ j < N*w.len ∧
    |z| ≤ alphabet N ∧ z%2=1 ∧ Hit p N r d z v.len j w.col

theorem advance (hm : Monotone ρ) (hu : Tendsto ρ atTop atTop)
    (hp : Function.Injective p) (h4 : FourFree p) (hd : 0 < d) :
    ∃ w : Prefix a ρ, Link v p r d w := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (tendsto_atTop.mp hu (a.misses v.len v.col+150))
  obtain ⟨u,he,hk,hl⟩ := v.prolong hm (K+v.len)
  obtain ⟨j,y,z,hj,hy,hz,ho,hc,hw⟩ := restart a.guide hp h4 r d hd
    (dvd_mul_right N u.len) u.col v.len
  have hn : 0 < N := by have := a.size;omega
  have hu' : u.len ≤ j/N := (Nat.le_div_iff_mul_le hn).mpr (by rwa [mul_comm])
  have hm' : ∀ i ≤ j/N+1, a.misses i y ≤ ρ i := by
    intro i hi
    by_cases h : i ≤ u.len
    · rw [a.same ((pow_dvd_pow _ (Nat.mul_le_mul_left N h)).trans hy)]
      exact u.valid i h
    exact (a.mono y hi).trans ((u.fee hc).trans
      ((Nat.add_le_add_right hl 150).trans (hK i (by omega))))
  have hg := (pow_dvd_pow (2:ℤ) (Nat.mul_le_mul_left N he.1)).trans hy
  have hf : (2:ℤ)^(N*v.len) ∣ y-v.col := by
    rw [show y-v.col=(y-u.col)+(u.col-v.col) by ring];exact dvd_add hg he.2
  have hx : v.len < u.len := by omega
  exact ⟨⟨j/N+1,y,hm'⟩,⟨by change _ ≤ j/N+1;omega,hf⟩,by change _ < j/N+1;omega,j,z,
    (Nat.mul_lt_mul_of_pos_left hx hn).trans_le hj,Nat.lt_mul_div_succ j hn,hz,ho,hw⟩

end Prefix

end Erdos195.Reef

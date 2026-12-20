import Erdos195.PhaseWindow
import Erdos195.RayBits

/-! # Synchronizing all the odd parts around one dyadic multiple -/

namespace Erdos195.Parallel

def OddBy (g z : ℤ) := ∃ i : ℤ, z = (2*i+1)*g

structure Sweep (M H : ℤ) (T : ℤ → ℤ → Prop) : Prop
    extends Chart (H-2*M) (H+4*M) T where
  high : 12*M < H
  anchor : ∀ l : ℕ, (2:ℤ)^l ≤ 2*M → 2*2^l ∣ H

variable {T : ℤ → ℤ → Prop} {U V M H a b g z x y : ℤ}

theorem OddBy.neg (h : OddBy g z) : OddBy g (-z) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨-i-1,by ring⟩

theorem OddBy.nonzero (h : OddBy g z) (hg : 0 < g) : z ≠ 0 := by
  obtain ⟨i,rfl⟩ := h
  exact mul_ne_zero (by omega) hg.ne'

theorem OddBy.bound (h : OddBy g z) (hg : 0 < g) (hz : -2*M ≤ z ∧ z ≤ 2*M) :
    g ≤ 2*M := by
  have hn := h.nonzero hg
  obtain ⟨i,hi⟩ := h
  have hd : g ∣ z := ⟨2*i+1,by rw [hi,mul_comm]⟩
  have := Int.natAbs_le_of_dvd_ne_zero hd hn
  omega

theorem OddBy.shift (h : OddBy g z) (hh : 2*g ∣ H) : OddBy g (H+z) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := hh
  exact ⟨i+j,by ring⟩

theorem Chart.small (c : Chart U V T)
    (hu : 0 < U) (hg : 0 < g) (ha : U ≤ a) (hv : a+g ≤ V) (ho : OddBy g a) :
    Tog (T a) g := by
  obtain ⟨i,hi⟩ := ho
  have hi' : 0 ≤ i := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg (show 2*i+1 ≤ 0 by omega) hg.le
    omega
  apply square_tog (c.turn _ ha (by omega)) (c.turn (a+g) (by omega) hv)
    (c.face _ _ ha (by omega) (by omega) hv) (c.face _ _ (by omega) hv ha (by omega))
    i.toNat _ rfl
  rwa [Int.toNat_of_nonneg hi']

theorem Chart.sync (c : Chart U V T)
    (hu : 0 < U) (hg : 0 < g) (ha : U ≤ a) (hav : a+g ≤ V) (hao : OddBy g a)
    (hb : U ≤ b) (hbv : b+g ≤ V) (hbo : OddBy g b) (x : ℤ) :
    T a x ↔ T b x := by
  have fa := c.small hu hg ha hav hao
  have fb := c.small hu hg hb hbv hbo
  have flip₁ : T a (x+b) ↔ ¬ T a x := by
    obtain ⟨i,hi⟩ := hbo
    rw [hi,fa.odd]
  have flip₂ : T b (x+a) ↔ ¬ T b x := by
    obtain ⟨i,hi⟩ := hao
    rw [hi,fb.odd]
  have h₁ := c.face _ _ ha (by omega) hb (by omega) x
  have h₂ := c.face _ _ hb (by omega) ha (by omega) x
  tauto

namespace Sweep

variable (s : Sweep M H T)
include s

theorem phase {l : ℕ} (ho : OddBy (2^l) z) (hz : -2*M ≤ z ∧ z ≤ 2*M) (x : ℤ) :
    T (H+z) x ↔ T (H+2^l) x := by
  have hg : (0:ℤ) < 2^l := by positivity
  have hm := ho.bound hg hz
  have hd := s.anchor _ hm
  have := s.high
  exact s.sync (by omega) hg (by omega) (by omega) (ho.shift hd)
    (by omega) (by omega) (OddBy.shift (by exact ⟨0,by ring⟩) hd) x

theorem tick {l : ℕ} (h : (2:ℤ)^l ≤ 2*M) : Tog (T (H+2^l)) (2^l) := by
  have hg : (0:ℤ) < 2^l := by positivity
  have := s.high
  exact s.small (by omega) hg (by omega) (by omega)
    (OddBy.shift (by exact ⟨0,by ring⟩) (s.anchor _ h))

theorem opposed (hne : z ≠ 0) (hz : -2*M ≤ z ∧ z ≤ 2*M) (x : ℤ) :
    T (H+z) x ↔ ¬ T (H+(-z)) (x-z) := by
  obtain ⟨l,r,a,b,_,_,hp,hx,hy⟩ := Ray.split_exists hne
  have ho : OddBy (2^l) z := by
    refine ⟨(a-b)/2,?_⟩
    rw [show 2*((a-b)/2)+1 = a-b by omega]
    calc
      z = (2:ℤ)^l*a+r-(2^l*b+r) := by omega
      _ = (a-b)*2^l := by ring
  have ht := s.tick (ho.bound (by positivity) hz)
  rw [s.phase ho hz,s.phase ho.neg (by omega)]
  obtain ⟨i,hi⟩ := ho.neg
  rw [sub_eq_add_neg,hi,ht.odd,not_not]

/-- At every node, choose the losing side of the probes. -/
theorem slow (l : ℕ) (r : ℤ) :
    ∃ j : ℤ, 0 ≤ j ∧ j < 2 ∧ ∀ x z : ℤ, x%2 = j →
      OddBy (2^l) z → -2*M ≤ z ∧ z ≤ 2*M → ¬ T (H+z) (2^l*x+r) := by
  classical
  refine ⟨if T (H+2^l) r then 1 else 0,by split <;> omega,by split <;> omega,?_⟩
  intro x z hx ho hz
  have ht := s.tick (ho.bound (by positivity) hz)
  rw [s.phase ho hz,add_comm _ r,mul_comm ((2:ℤ)^l) x,ht.move]
  split at hx
  · next hy => rw [ite_eq_right (by omega),not_not]; exact hy
  · next hy => rw [ite_eq_left hx]; exact hy

end Sweep
end Erdos195.Parallel

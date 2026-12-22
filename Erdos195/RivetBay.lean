import Erdos195.RivetBits

/-!
# Relocating the high collision to the fast half

The long terminal pool need not name its first bit. If its top point
is slow, ordinary finite saturation fills the desired fast residue
instead. Use quotients well away from zero so that all four sites
are outside the previous radius.
-/

namespace Erdos195.Rivet

open Island Ray

variable {s r v : State} {K J : ℕ}

theorem even_mesh {K : ℕ} (a : 0 < K) (z : ℤ) : 2^K*z%2 = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  rw [pow_succ, mul_comm _ (2:ℤ), mul_assoc]
  omega

theorem deep (h : Round s r K) : 2*(s.M:ℤ)+2 ≤ 2^K := by
  have := h.large
  have a : 2*(K:ℤ) ≤ 2^K := by exact_mod_cast twice_pow K
  omega

theorem slip (h : Round s r K) (hm : 9 ≤ s.M) :
    ∃ u : ℤ, 0 ≤ u ∧ u < 2^K ∧ Fast (select s.t s.e K) u ∧
      ∀ z : ℤ, 2 ≤ z → z ≤ 8 → r.t.revTape.Seen (2^K*z+u) := by
  obtain ⟨F,t⟩ := h.batch
  obtain ⟨u,i,j,p⟩ := thick_batch (l := 0) h (by omega) t
  have a : 0 < K := by have := h.large; omega
  have k := deep h
  have low := (select_low s.t s.e a).1
  have key : bit (select s.t s.e K) 0 0 = bit s.e 0 0 := by unfold bit; rw [low]
  by_cases f : Fast s.e u
  · refine ⟨u,i,j,by unfold Fast at *; rwa [key],?_⟩
    exact fun z g l => (t.atEnd _).mpr (.inr (p z (by omega) (by omega)))
  let d := bit s.e 0 0
  have hd : d = 0 ∨ d = 1 := bit_cases _ _ _
  refine ⟨d,by omega,by omega,by unfold Fast; rw [key]; change d%2 = d; omega,?_⟩
  intro z g l
  have hi := even_mesh a z
  have hj := even_mesh a 17
  have c : Wins s.e 0 (2^K*z+d) (2^K*17+u) :=
    wins_zero (by unfold Fast; change _ = d; omega)
      (by unfold Fast at f; omega)
  have f₁ := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (2:ℤ)^K)
  have f₂ := mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (2:ℤ)^K)
  apply (t.atEnd _).mpr
  exact .inr (t.sat.smaller _ (p 17 (by decide) (by decide)) _
    (by omega) (by omega) (c.1.index_lt a c.2))

structure Fault (s r : State) (K : ℕ) (b c : ℤ) : Prop where
  big : (s.M:ℤ) < b
  out : c < -(s.M:ℤ)-1
  seen : r.t.revTape.Seen b
  outer : r.t.revTape.Seen (2*b-c)
  quick : Fast (select s.t s.e K) b
  swift : Fast (select s.t s.e K) c
  jump : Wins (select s.t s.e K) K (2*b-c) b
  turn : Wins (select s.t s.e K) K c (2*c-b)

theorem fault (h : Round s r K) (hm : 9 ≤ s.M) :
    ∃ b c, Fault s r K b c := by
  obtain ⟨u,hu,hu',f,p⟩ := slip h hm
  let e := select s.t s.e K
  let i := bit e K u
  have hi : i = 0 ∨ i = 1 := bit_cases _ _ _
  let b := 2^K*(3-i)+u
  let c := 2^K*(-2-i)+u
  have j : 2*b-c = 2^K*(8-i)+u := by unfold b c; ring
  have k : 2*c-b = 2^K*(-7-i)+u := by unfold b c; ring
  have size := deep h
  have t : 0 < K := by have := h.large; omega
  have hb : (s.M:ℤ) < b := by unfold b; rcases hi with z|z <;> rw [z] <;> norm_num <;> omega
  have hc : c < -(s.M:ℤ)-1 := by unfold c; rcases hi with z|z <;> rw [z] <;> norm_num <;> omega
  have even (z : ℤ) : Fast e (2^K*z+u) := by
    have := even_mesh t z
    unfold Fast at *
    change u%2 = bit e 0 0 at f
    omega
  refine ⟨b,c,hb,hc,p _ (by omega) (by omega),j.symm ▸ p _ (by omega) (by omega),
    even _,even _,?_,?_⟩
  · rw [j]
    refine ⟨⟨u,8-i,3-i,hu,hu',by omega,rfl,rfl⟩,?_⟩
    exact (code_split e K u (by omega : (8-i)%2 ≠ (3-i)%2)).mpr
      (by change (8-i)%2 = i; omega)
  · rw [k]
    refine ⟨⟨u,-2-i,-7-i,hu,hu',by omega,rfl,rfl⟩,?_⟩
    exact (code_split e K u (by omega : (-2-i)%2 ≠ (-7-i)%2)).mpr
      (by change (-2-i)%2 = i; omega)

end Erdos195.Rivet

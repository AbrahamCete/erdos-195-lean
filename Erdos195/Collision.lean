import Erdos195.Growth
import Erdos195.Islands

/-!
# Sharpness: every nontrivial odd part occurs

The upper construction cannot be turned into a counterexample merely
by changing the low keys, enlarging the depths or using thinner batches
satisfying the same saturation condition. Every sufficiently late pair of
successive batches forces a four of each prescribed odd part at least
three, at the exact first new depth.
-/

namespace Erdos195.Island

open Ray

variable {s r v : State} {K J : ℕ} {a b : ℤ}

private theorem reverse_after (h : Round s r K) (h' : Round r v J)
    (sp : Split K a b)
    (hlt : code (select s.t s.e K) a < code (select s.t s.e K) b) :
    code (select r.t r.e J) (rev a) < code (select r.t r.e J) (rev b) := by
  have hk : K < J := by have := h.jump; have := h'.large; omega
  apply (sp.mirror.congr (select_low _ _ hk).1).mpr
  rw [h.key]
  apply sp.symm.dual_lt
  exact sp.turn (by intro x; simp [update]) hlt

private theorem realize (h : Round s r K) (h' : Round r v J)
    (sp : Split K a b) (ha : r.t.revTape.Seen a) (hb : r.t.revTape.Seen b)
    (h₁ : s.M < b) (h₂ : b < a) (h₃ : 2*b-a < -(s.M:ℤ))
    (hlt : code (select s.t s.e K) a < code (select s.t s.e K) b) :
    v.t.p a < v.t.p b ∧ v.t.p b < v.t.p (2*b-a) ∧ v.t.p (2*b-a) < v.t.p (3*b-2*a) := by
  have hg : Grows r.t.revTape v.t := by simpa using h'.grows.revTape
  have hm := r.bound' _ ha
  have hout (x : ℤ) (hx : x < -(s.M:ℤ)) : ¬r.t.revTape.Seen x := by
    intro hy
    have := h.fresh hy (fun hz => by have := s.bound _ hz; omega)
    omega
  have hc := hout (2*b-a) h₃
  have hd := hout (3*b-2*a) (by omega)
  have hcr := h'.cover (rev (2*b-a)) (by unfold rev; omega) (by unfold rev; omega)
  have hdr := h'.cover (rev (3*b-2*a)) (by unfold rev; omega) (by unfold rev; omega)
  obtain ⟨_,hs⟩ := h.batch
  obtain ⟨_,hu⟩ := h'.batch
  refine ⟨hg.lt ?_,hg.lt (lt_of_lt_of_le hb (not_lt.mp hc)),?_⟩
  · have hn (x : ℤ) (hx : s.M < x) : ¬s.t.Seen x :=
      fun hy => by have := s.bound _ hy; omega
    exact (hs.sorted _ _ ha (hn a (by omega)) hb (hn b h₁)).mpr hlt
  · simpa using (hu.sorted _ _ hcr hc hdr hd).mpr
      (reverse_after h h' sp.last ((sp.order_last _).mpr hlt))

/-- The extra restrictions are on the batches, not on arbitrary
permutations. For fixed q the hypothesis on the old radius is eventual. -/
theorem saturation_forces_four (h : Round s r K) (h' : Round r v J)
    (q : ℕ) (hq : 3 ≤ q) (ho : q%2 = 1) (hm : 2*q+9 ≤ s.M) :
    ∃ a b : ℤ, a-b = 2^K*(q:ℤ) ∧ v.t.p a < v.t.p b ∧
      v.t.p b < v.t.p (2*b-a) ∧ v.t.p (2*b-a) < v.t.p (3*b-2*a) := by
  obtain ⟨F,hs⟩ := h.batch
  obtain ⟨u,hu,hu',hp⟩ := thick_batch h hm hs
  let i := bit (select s.t s.e K) K u
  have hi : i = 0 ∨ i = 1 := bit_cases _ _ _
  let b := (2:ℤ)^K*(1-i)+u
  let a := (2:ℤ)^K*(1-i+q)+u
  have he : a-b = 2^K*(q:ℤ) := by unfold a b; ring
  have hv : 2*(s.M:ℤ) < 2^K := by
    have := h.large
    have hh : 2*(K:ℤ) ≤ 2^K := by exact_mod_cast twice_pow K
    omega
  have hb : (s.M:ℤ) < b ∧ b < 2*2^K := by
    unfold b
    rcases hi with he' | he'
    · rw [he']
      simp only [sub_zero,mul_one]
      omega
    · have hseen : s.t.Seen (u-2^K) := by
        unfold i at he'
        rw [bit_canonical _ _ hu hu'] at he'
        by_contra hn
        simp [select, hn] at he'
      have := s.bound _ hseen
      rw [he', sub_self, mul_zero]
      omega
  have ha : 2^K*3 ≤ (2:ℤ)^K*(q:ℤ) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have sp : Split K a b := ⟨u,_,_,hu,hu',by omega,rfl,rfl⟩
  refine ⟨a,b,he,realize h h' sp ?_ ?_ hb.1 (by omega) (by omega) ?_⟩
  · exact (hs.atEnd _).mpr (.inr (hp _ (by omega) (by omega)))
  · exact (hs.atEnd _).mpr (.inr (hp _ (by omega) (by omega)))
  · unfold a b
    exact (code_split _ _ _ (by omega)).mpr (by change (1-i+(q:ℤ))%2 = i; omega)

namespace Chain

variable {T : ℕ} {g : ℕ → ℕ} (c : Chain T g)

theorem to_rank {i : ℕ} (h : (c.actual i).p a < (c.actual i).p b) :
    c.rank a < c.rank b := by
  have ha : (c.actual i).Seen a := h.trans_le ((c.actual i).bound _)
  have g' := c.later (show i ≤ i+b.natAbs+2 by omega)
  rw [c.fixed (g'.seen ha),c.fixed (c.covers (i+b.natAbs) b (by omega))]
  exact g'.lt h

theorem occurs (q : ℕ) (hq : 3 ≤ q) (ho : q%2 = 1) (i : ℕ) (hi : 2*q+9 ≤ i) :
    ∃ a b : ℤ, (b-a).natAbs = 2^(cut T g (c.s i))*q ∧
      ((i%2 = 0 ∧ b < a) ∨ (i%2 = 1 ∧ a < b)) ∧ c.rank a < c.rank b ∧ c.rank b < c.rank (2*b-a) ∧
      c.rank (2*b-a) < c.rank (3*b-2*a) := by
  obtain ⟨x,y,hxy,h₁,h₂,h₃⟩ := saturation_forces_four (c.step i) (c.step (i+1))
    q hq ho (hi.trans (c.radius i))
  have he : (x-y).natAbs = 2^(cut T g (c.s i))*q := by
    rw [hxy,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    rfl
  have hpos : 0 < (2:ℤ)^cut T g (c.s i)*(q:ℤ) := by
    have : 0 < q := by omega
    positivity
  by_cases ht : (i+2)%2 = 0
  · refine ⟨x,y,by omega,by omega,c.to_rank (i := i+2) ?_,c.to_rank (i := i+2) ?_,
      c.to_rank (i := i+2) ?_⟩ <;> simp only [actual, ite_eq_left ht] <;> assumption
  · have h₄ : 2*rev y-rev x = rev (2*y-x) := by unfold rev; omega
    have h₅ : 3*rev y-2*rev x = rev (3*y-2*x) := by unfold rev; omega
    refine ⟨rev x,rev y,by unfold rev; omega,by unfold rev; omega,c.to_rank (i := i+2) ?_,
      c.to_rank (i := i+2) ?_,c.to_rank (i := i+2) ?_⟩ <;>
        simp only [actual,ite_eq_right ht,h₄,h₅,Tape.p_rev] <;> assumption

end Chain
end Erdos195.Island

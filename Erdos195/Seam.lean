import Erdos195.Alternate

/-!
# An ordered four at a change of sign

If b and c have opposite signs, then a,b must occur in a single batch
and c,d in the very next one. On low levels their binary comparisons
are incompatible. The remaining high comparison avoids zero and has
odd part at least three, not just positive 2-adic valuation.
-/

namespace Erdos195.Island

open Ray

def Inside (L U : ℕ) (x : ℤ) := L ≤ x.natAbs ∧ x.natAbs ≤ U

def Depth (L U d : ℕ) := ∃ k q : ℕ,
  L ≤ k ∧ k ≤ U ∧ 3 ≤ q ∧ q%2 = 1 ∧ d = 2^k*q

structure Bounds (L U : ℕ) (a b : ℤ) : Prop where
  first : Inside L U a
  second : Inside L U b
  third : Inside L U (2*b-a)
  last : Inside L U (3*b-2*a)
  depth : Depth L U (b-a).natAbs

theorem Bounds.widen {K U : ℕ} {a b : ℤ} (h : Bounds K (U-1) a b) :
    Bounds (K-1) U a b := by
  obtain ⟨h₁,h₂,h₃,h₄,k,q,hk,hu,hq,ho,hd⟩ := h
  refine ⟨?_,?_,?_,?_,⟨k,q,by omega,by omega,hq,ho,hd⟩⟩ <;> unfold Inside at * <;> omega

theorem Bounds.reflect {K U : ℕ} {a b : ℤ} (h : Bounds K (U-1) (rev a) (rev b))
    (hU : 0 < U) : Bounds (K-1) U a b := by
  obtain ⟨h₁,h₂,h₃,h₄,k,q,hk,hu,hq,ho,hd⟩ := h
  have he : (b-a).natAbs = (rev b-rev a).natAbs := by unfold rev; omega
  rw [← he] at hd
  refine ⟨?_,?_,?_,?_,⟨k,q,by omega,by omega,hq,ho,hd⟩⟩ <;>
    unfold Inside at * <;> unfold rev at * <;> omega

private theorem factor {k : ℕ} {a b : ℤ} (s : Split k a b) (h : (2:ℤ)^k < a-b) :
    ∃ q : ℕ, 3 ≤ q ∧ q%2 = 1 ∧ (b-a).natAbs = 2^k*q := by
  obtain ⟨r,x,y,_,_,hd,rfl,rfl⟩ := s
  rw [show (2:ℤ)^k*x+r-(2^k*y+r) = 2^k*(x-y) by ring] at h
  have hx : 1 < x-y := by
    by_contra! hle
    exact h.not_ge ((mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (2:ℤ)^k)).trans_eq
      (mul_one _))
  refine ⟨(x-y).natAbs,by omega,by omega,?_⟩
  rw [show (2:ℤ)^k*y+r-(2^k*x+r) = -(2^k*(x-y)) by ring,Int.natAbs_neg,
    Int.natAbs_mul,Int.natAbs_pow]
  rfl

theorem twice_pow (k : ℕ) : 2*k ≤ 2^k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := k)
    omega

variable {s r v : State} {K J : ℕ} {a b : ℤ}

private theorem next_comparison (h' : Round r v J)
    (ha : r.t.revTape.Seen a) (hb : r.t.revTape.Seen b)
    (hb' : 0 ≤ b) (hc : 2*b-a < 0) (hn : ¬r.t.revTape.Seen (2*b-a))
    (hcd : v.t.p (2*b-a) < v.t.p (3*b-2*a)) :
    code (select r.t r.e J) (rev (2*b-a)) < code (select r.t r.e J) (rev (3*b-2*a)) := by
  have hma := r.bound' _ ha
  have hmb := r.bound' _ hb
  have h₁ : v.t.revTape.Seen (rev (2*b-a)) :=
    h'.cover _ (by unfold rev; omega) (by unfold rev; omega)
  have h₂ : v.t.revTape.Seen (rev (3*b-2*a)) :=
    h'.cover _ (by unfold rev; omega) (by unfold rev; omega)
  have hn' : ¬r.t.Seen (rev (3*b-2*a)) := by
    intro hs
    have hg : Grows r.t.revTape v.t := by simpa using h'.grows.revTape
    exact hn (hg.earlier hs hcd).1
  exact h'.sorted h₁ hn h₂ hn' (by simpa using hcd)

theorem seam (h : Round s r K) (h' : Round r v J)
    (hb : r.t.revTape.Seen b) (hf : ¬s.t.Seen b)
    (hab : r.t.revTape.p a < r.t.revTape.p b) (hc : 2*b-a < 0)
    (hn : ¬r.t.revTape.Seen (2*b-a))
    (hcd : v.t.p (2*b-a) < v.t.p (3*b-2*a)) :
    Bounds K (top r - 1) a b := by
  have ha : r.t.revTape.Seen a := hab.trans hb
  have hb' := h.fresh hb hf
  have ho : ¬s.t.Seen a := fun hs =>
    hn (h.grows.seen (s.prior _ (by omega) hs _ (by omega) hc))
  have hnc : ¬s.t.Seen (2*b-a) := fun hs => hn (h.grows.seen hs)
  have hp := h.sorted ha ho hb hf hab
  have hq := next_comparison h' ha hb hb' hc hn hcd
  obtain ⟨k,sp⟩ := split_exists (show a ≠ b by omega)
  have hk : K ≤ k := by
    by_contra! he
    have hq' := (sp.last.mirror.congr (h.persists h' he)).mp hq
    exact lt_asymm hq' (sp.last.dual_lt ((sp.order_last _).mpr hp))
  obtain ⟨hl,hu⟩ := far_cross s.bound hk sp.third hc hb' hnc ((sp.order_third _).mpr hp)
  have hw : (2:ℤ)^k < a-b := by omega
  obtain ⟨q,hq₁,hq₂,hq₃⟩ := factor sp hw
  have hma := r.bound' _ ha
  have hmb := r.bound' _ hb
  have hx := h.large
  have hm : 2*(k:ℤ) ≤ 2^k := by exact_mod_cast twice_pow k
  refine ⟨?_,?_,?_,?_,⟨k,q,hk,?_,hq₁,hq₂,hq₃⟩⟩ <;> unfold top <;>
    (try unfold Inside) <;> omega

end Erdos195.Island

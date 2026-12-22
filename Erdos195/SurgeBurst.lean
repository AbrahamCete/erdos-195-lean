import Erdos195.SurgePacket
import Erdos195.SurgeCompass
import Mathlib.Analysis.PSeries

/-!
# An alternative at one fixed dyadic view

Either one fixed progression keeps turning, or the costs of successive
strides can exceed every summable logarithmic envelope in a single octave,
or the view is quiet. The first two alternatives need no four-exclusion.
-/

namespace Erdos195.Surge
open Tide Chord Beacon Filter

def Persistent (p : Ranking) : Prop :=
  ∃ (j : ℕ) (r : ℤ),
    (∀ L : ℤ, ∃ x ≥ L, x%2^j = r ∧ Asc p x (2^j)) ∨
    (∀ L : ℤ, ∃ x ≥ L, x%2^j = r ∧ Desc p x (2^j))

/-- The ceiling on the stride is logarithmic in the location of the packet.
One view must work simultaneously for all the envelopes and deadlines. -/
def Burst (p : Ranking) : Prop :=
  ∀ a : ℕ → ℕ, Cheap a → ∀ (J N : ℕ) (L : ℤ),
    ∃ (j : ℕ) (X : ℤ) (E : Finset ℤ), J ≤ j ∧ L ≤ X ∧ (2:ℤ)^(2^j:ℕ) ≤ X ∧
      Packet p X j (a j) E ∧
      ∀ x ∈ E, N ≤ p x ∧ N ≤ p (x+2^(j+2)) ∧ N ≤ p (x+2*2^(j+2))

def Storm (p : Ranking) := ∃ k r, Persistent (zoom p k r) ∨ Burst (zoom p k r)

variable {p : Ranking}

theorem persistent (hp : Function.Injective p) (h : ¬ Fades p) : Persistent p := by
  unfold Fades at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  let d : ℤ := 2^j
  have hd : 0 < d := by unfold d; positivity
  have hit : ∃ᶠ x in (atTop : Filter ℤ), ∃ i : Fin (2^j),
      (x%d = i ∧ Asc p x d) ∨ (x%d = i ∧ Desc p x d) := by
    refine frequently_atTop.mpr fun L => ?_
    obtain ⟨x,hx,ht⟩ := hj L
    have hz := Int.emod_nonneg x hd.ne'
    have hb : (x%d).toNat < 2^j := (Int.toNat_lt hz).mpr (by
      push_cast; exact Int.emod_lt_of_pos x hd)
    refine ⟨x,hx,⟨(x%d).toNat,hb⟩,?_⟩
    change Turn p d x at ht
    have he := Int.toNat_of_nonneg hz
    unfold Turn Fast at ht
    rw [show x+d+d=x+2*d by ring] at ht
    have := hp.ne (by omega : x ≠ x+d)
    have := hp.ne (by omega : x+d ≠ x+2*d)
    by_cases hxy : p x < p (x+d)
    · exact .inl ⟨he.symm,hxy,ht.mp hxy⟩
    · exact .inr ⟨he.symm,by omega,by omega⟩
  obtain ⟨i,hi⟩ := frequently_exists.mp hit
  exact ⟨j,i,(frequently_or_distrib.mp hi).imp frequently_atTop.mp frequently_atTop.mp⟩

theorem burst (hp : Function.Injective p) (h : Fades p)
    (hbad : ¬Quiet p) : Burst p := by
  intro a hs J N L
  obtain ⟨A,ha⟩ := h.uniform (J+2)
  obtain ⟨B,hb⟩ := prior hp N
  have hn : ¬Capped p (allowance a) := fun hc => hbad ⟨h,_,hs.allowance,hc⟩
  unfold Capped at hn
  push Not at hn
  obtain ⟨X,hx,j,hj,hc⟩ := hn (max (max L 1) (max A B))
  obtain ⟨E,he⟩ := pack hp a X (by omega) j hc
  have he' : J ≤ j := by
    by_contra! hlt
    have hz : (Board.mk p X (2*X)).starts (2^(j+2)) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx'
      obtain ⟨⟨hl,_⟩,ht⟩ := (Board.mem _ _ _).mp hx'
      exact ha (j+2) (by omega) x (le_trans (by omega : A ≤ X) hl) ht
    rw [hz,Finset.card_empty] at hc
    exact (by positivity : 0 < (2:ℕ)^(allowance a j)).not_ge hc
  refine ⟨j,X,E,he',by omega,hj,he,fun x hy => ?_⟩
  have := (he.window x hy).1
  have hd : (0:ℤ) < 2^(j+2) := by positivity
  exact ⟨hb _ (by omega),hb _ (by omega),hb _ (by omega)⟩

theorem calm_or_storm (hp : Function.Injective p) : Calm p ∨ Storm p := by
  by_cases h : Calm p
  · exact .inl h
  unfold Calm AtNodes at h
  push Not at h
  obtain ⟨k,r,hk⟩ := h
  right
  refine ⟨k,r,?_⟩
  by_cases g : Fades (zoom p k r)
  · exact .inr (burst (zoom_inj hp _ _) g hk)
  · exact .inl (persistent (zoom_inj hp _ _) g)

/-- An explicit almost doubly exponential packet size, with an arbitrary
fixed multiplier in its exponent. -/
def tariff (D j : ℕ) := D * (2^j / (j+1)^2)

theorem cheap_tariff (D : ℕ) : Cheap (tariff D) := by
  have hs := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (hs.mul_left (D:ℝ))
  intro j
  unfold tariff
  rw [Nat.cast_mul,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg D)
  refine (div_le_div_of_nonneg_right
    (Nat.cast_div_le (α := ℝ) (m := 2^j) (n := (j+1)^2)) (by positivity)).trans ?_
  push_cast
  exact le_of_eq (by field_simp)

end Erdos195.Surge

import Erdos195.Fold

/-!
# Shared endpoints of opposite obligations

The centre of a turn is both the head and the tail of a demand arrow.
A split is obstructed if each child contains a centre with both its
neighbours in the other child. The two turns need not be disjoint.
-/

namespace Erdos195.Pivot

open Ray

/-- Membership of the child of `A` at depth `k`. -/
def Face (k : ℕ) (A x : ℤ) := (2:ℤ)^(k+1) ∣ x - A

/-- The window in the outer columns of the grid. -/
def Shell (W T : ℕ) (x : ℤ) :=
  ∃ i u : ℤ, 12 < i.natAbs ∧ i.natAbs ≤ 295 ∧ 0 ≤ u ∧ u < W ∧ x = i*T+u

/-- There are arrows `y → x → z`, with the centre on the A side. -/
def Turn (p : Ranking) (n W T k : ℕ) (A B : ℤ) :=
  ∃ x y z, Shell W T x ∧ Shell W T y ∧ Shell W T z ∧
    Face k A x ∧ Face k B y ∧ Face k B z ∧ Demand p n x y ∧ Demand p n z x

def Fork (p : Ranking) (n W T : ℕ) :=
  ∃ k < W, ∃ A B, Split k A B ∧ Turn p n W T k A B ∧ Turn p n W T k B A

/-- No split has opposing turns, inside any common grid shell. -/
def Unforked (p : Ranking) (n : ℕ) := ∀ W T, ¬Fork p n W T

variable {p : Ranking} {n W T k : ℕ} {A B x y z : ℤ}

theorem Face.refl (k : ℕ) (A : ℤ) : Face k A A := by simp [Face]

theorem Face.trans (h : Face k A x) (g : Face k x y) : Face k A y := by
  unfold Face at *
  rw [show y-A = (y-x)+(x-A) by ring]
  exact Int.dvd_add g h

theorem Face.move (h : Face k A x) (ht : (2:ℤ)^(k+1) ∣ (T:ℤ)) (i : ℤ) :
    Face k A (i*T+x) := by
  apply h.trans
  simpa [Face] using dvd_mul_of_dvd_right ht i

theorem Face.separate (s : Split k A B) (h : Face k A x) (g : Face k B y)
    (e : Preference) : code e x < code e y ↔ code e A < code e B := by
  obtain ⟨r,a,b,_,_,hab,rfl,rfl⟩ := s
  obtain ⟨l,hl⟩ := h
  obtain ⟨m,hm⟩ := g
  have he : x = (2:ℤ)^k*(a+2*l)+r := by rw [eq_add_of_sub_eq hl, pow_succ]; ring
  have hf : y = (2:ℤ)^k*(b+2*m)+r := by rw [eq_add_of_sub_eq hm, pow_succ]; ring
  rw [he,hf,code_split e k r (a := a+2*l) (b := b+2*m) (by omega),
    code_split e k r hab]
  omega

theorem Face.ne (s : Split k A B) (h : Face k A x) (g : Face k B y) : x ≠ y := by
  let e : Preference := fun _ _ => 0
  intro he
  subst y
  rcases code_cases s.ne e with h₀ | h₀
  · exact lt_irrefl _ ((Face.separate s h g e).mpr h₀)
  · exact lt_irrefl _ ((Face.separate s.symm g h e).mpr h₀)

theorem Shell.bounds (h : Shell W T x) :
    13*T < x.natAbs + W ∧ x.natAbs < 295*T+W := by
  obtain ⟨i,u,hi,hu,hu₀,hu₁,rfl⟩ := h
  have hl := Nat.mul_le_mul_right T (show 13 ≤ i.natAbs from hi)
  have hr := Nat.mul_le_mul_right T hu
  rw [← Int.natAbs_natCast T,← Int.natAbs_mul] at hl hr
  omega

/-- Only reversal of outstanding demands is needed; no restriction on
single-old-term progressions is used in this obstruction. -/
theorem unforked_of_fold {e : Preference} {D : Set ℤ}
    (h : ∀ x y, Demand p n x y → Fold.Before e D y x) : Unforked p n := by
  have bad {W T k A B} (s : Split k A B) (t : Turn p n W T k A B)
      (he : code e A < code e B) : False := by
    obtain ⟨x,y,z,_,_,_,hx,hy,hz,hxy,hzx⟩ := t
    exact (Fold.reverse.mp (h _ _ hzx)).2.1 ((Face.separate s hx hz e).mpr he)
      ((Fold.reverse.mp (h _ _ hxy)).1 ((Face.separate s hx hy e).mpr he))
  rintro W T ⟨k,_,A,B,s,t,u⟩
  exact (code_cases s.ne e).elim (bad s t) (bad s.symm u)

theorem unforked {e : Preference} {D : Set ℤ} (h : Fold.Test p n e D) : Unforked p n :=
  unforked_of_fold h.2.1

theorem Turn.forces {R : RelationZ} (h : Turn p n W T k A B) (hc : Completion p n R) :
    ∃ x y z, Shell W T x ∧ Shell W T y ∧ Shell W T z ∧
      Face k A x ∧ Face k B y ∧ Face k B z ∧ n ≤ p x ∧ n ≤ p y ∧ n ≤ p z ∧
      R y x ∧ R x z := by
  obtain ⟨x,y,z,s,t,u,hx,hy,hz,hxy,hzx⟩ := h
  exact ⟨x,y,z,s,t,u,hx,hy,hz,hxy.2.2.1,hxy.2.2.2,hzx.2.2.1,
    hc.demands hxy,hc.demands hzx⟩

end Erdos195.Pivot

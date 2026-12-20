import Erdos195.FiniteColours

/-!
# Ordered crossings survive an internal turn

A crossing is an up-pair in the order, going from the left half-line to
the right half-line. A family of such pairs has disjoint time intervals.
Neither an ambient path nor a bound on jumps is assumed.
-/

namespace Erdos195.Travel

/-- All crossings must use the sampling interval `[L,H]`. The spatial
interface is `[a,b]` and the available ranks start at `t`. -/
inductive Pack (p : Ranking) (L H a b : ℤ) : ℕ → ℕ → Prop
  | nil (t : ℕ) : Pack p L H a b t 0
  | cons {t n : ℕ} (x y : ℤ) (hx : L ≤ x ∧ x ≤ a) (hy : b ≤ y ∧ y ≤ H)
      (time : t ≤ p x) (step : p x < p y)
      (more : Pack p L H a b (p y + 1) n) : Pack p L H a b t (n+1)

variable {p : Ranking} {L H a b u v : ℤ} {n t : ℕ}

theorem Pack.start (h : Pack p L H a b t n) {t' : ℕ} (ht : t' ≤ t) :
    Pack p L H a b t' n := by
  cases h with
  | nil => exact .nil _
  | cons x y hx hy tx xy rest => exact .cons x y hx hy (ht.trans tx) xy rest

theorem Pack.narrow (h : Pack p L H a b t n) (ha : a ≤ u) (hb : v ≤ b) :
    Pack p L H u v t n := by
  induction h with
  | nil => exact .nil _
  | cons x y hx hy tx xy _ ih =>
    exact .cons x y ⟨hx.1,hx.2.trans ha⟩ ⟨hb.trans hy.1,hy.2⟩ tx xy ih

/-- A turn in either sense, not necessarily at the same place. -/
def Turn (p : Ranking) (X : ℕ → ℤ) : Prop :=
  (∃ i : ℕ, i < 3 ∧ p (X i) < p (X (i+1))) ∧
  (∃ i : ℕ, i < 3 ∧ p (X (i+1)) < p (X i))

theorem turn (hp : Function.Injective p) (x d : ℤ) (hd : 0 < d)
    (h4 : ∀ a b, L ≤ a → a ≤ H → L ≤ b → b ≤ H →
      L ≤ 2*b-a → 2*b-a ≤ H → L ≤ 3*b-2*a → 3*b-2*a ≤ H →
      p a < p b → p b < p (2*b-a) → p (2*b-a) < p (3*b-2*a) → False)
    (hl : L ≤ x) (hh : x+3*d ≤ H) :
    Turn p (fun i => x+(i:ℤ)*d) := by
  have E : p x ≠ p (x+d) := hp.ne (by omega)
  have F : p (x+d) ≠ p (x+2*d) := hp.ne (by omega)
  have G : p (x+2*d) ≠ p (x+3*d) := hp.ne (by omega)
  constructor
  · by_contra! h
    have g0 := h 0 (by decide)
    have g1 := h 1 (by decide)
    have g2 := h 2 (by decide)
    norm_num at g0 g1 g2
    have h' := h4 (x+3*d) (x+2*d) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    rw [show 2*(x+2*d)-(x+3*d) = x+d by omega,
      show 3*(x+2*d)-2*(x+3*d) = x by omega] at h'
    exact h' (by omega) (by omega) (by omega)
  · by_contra! h
    have g0 := h 0 (by decide)
    have g1 := h 1 (by decide)
    have g2 := h 2 (by decide)
    norm_num at g0 g1 g2
    have h' := h4 x (x+d) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    rw [show 2*(x+d)-x = x+2*d by omega,
      show 3*(x+d)-2*x = x+3*d by omega] at h'
    exact h' (by omega) (by omega) (by omega)

private def tint (n A B z : ℕ) (c : Fin (2*n+1)) : Fin (2*(n+1)+1) :=
  if z < A then ⟨0, by omega⟩
  else if z < B then ⟨1,by omega⟩
  else ⟨c.val+2,by omega⟩

private theorem slot {A B z z' : ℕ} {c c' : Fin (2*n+1)}
    (he : tint n A B z c = tint n A B z' c') :
    (z < A ↔ z' < A) ∧ (A ≤ z → (z < B ↔ z' < B)) ∧ (A ≤ z → B ≤ z → c = c') := by
  unfold tint at he
  split_ifs at he <;> simp only [Fin.mk.injEq] at he <;> omega

/-- Colour by the time gaps of a pack. A monochromatic turn in an unused
gap adds a new pair; in a used gap it splits one pair in two. -/
theorem Pack.slots (hp : Function.Injective p) (h : Pack p L H a b t n)
    (hl : L ≤ a) (hh : b ≤ H) :
    ∃ C : ℤ → Fin (2*n+1), ∀ X : ℕ → ℤ,
      (∀ i : ℕ, i < 4 → a < X i ∧ X i < b ∧ t ≤ p (X i) ∧ C (X i) = C (X 0)) →
      Turn p X → ∃ i : ℕ, i < 3 ∧ Pack p L H (X i) (X (i+1)) t (n+1) := by
  induction h with
  | nil t =>
    refine ⟨fun _ => 0,?_⟩
    intro X hX ht
    obtain ⟨i,hi,hu⟩ := ht.1
    have := hX i (by omega)
    have := hX (i+1) (by omega)
    exact ⟨i,hi,.cons (X i) (X (i+1)) (by omega) (by omega) (by omega) hu (.nil _)⟩
  | @cons t n x y hx hy tx xy rest ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨fun z => tint n (p x) (p y) (p z) (C z),?_⟩
    intro X hX ht
    have info (i : ℕ) (hi : i < 4) :=
      slot (show tint n (p x) (p y) (p (X 0)) (C (X 0)) =
        tint n (p x) (p y) (p (X i)) (C (X i)) from (hX i hi).2.2.2.symm)
    by_cases h0 : p (X 0) < p x
    · obtain ⟨i,hi,hu⟩ := ht.1
      obtain ⟨i1,i2,i3,_⟩ := hX i (by omega)
      obtain ⟨j1,j2,_,_⟩ := hX (i+1) (by omega)
      have := (info (i+1) (by omega)).1.mp h0
      refine ⟨i,hi,.cons (X i) (X (i+1)) (by omega) (by omega) i3 hu ?_⟩
      exact .cons x y (by omega) (by omega) (by omega) xy
        (rest.narrow (by omega) (by omega))
    have ha := le_of_not_gt h0
    by_cases h1 : p (X 0) < p y
    · obtain ⟨i,hi,hu⟩ := ht.2
      obtain ⟨i1,i2,_,_⟩ := hX i (by omega)
      obtain ⟨j1,j2,_,_⟩ := hX (i+1) (by omega)
      have hi' := ((info i (by omega)).2.1 ha).mp h1
      have hj' := mt (info (i+1) (by omega)).1.mpr h0
      have hne : p x ≠ p (X (i+1)) := hp.ne (by omega)
      refine ⟨i,hi,.cons x (X (i+1)) (by omega) (by omega) tx (by omega) ?_⟩
      exact .cons (X i) y (by omega) (by omega) (by omega) hi'
        (rest.narrow (by omega) (by omega))
    have hb := le_of_not_gt h1
    have tail (i : ℕ) (hi : i < 4) :
        a < X i ∧ X i < b ∧ p y+1 ≤ p (X i) ∧ C (X i) = C (X 0) := by
      obtain ⟨i1,i2,_,_⟩ := hX i hi
      have hne : p y ≠ p (X i) := hp.ne (by omega)
      have hi' := mt ((info i hi).2.1 ha).mpr h1
      exact ⟨i1,i2,by omega,((info i hi).2.2 ha hb).symm⟩
    obtain ⟨i,hi,more⟩ := hC X tail ht
    have := tail i (by omega)
    have := tail (i+1) (by omega)
    exact ⟨i,hi,.cons x y (by omega) (by omega) tx xy more⟩

end Erdos195.Travel

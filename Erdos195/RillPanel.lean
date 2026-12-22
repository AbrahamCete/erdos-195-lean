import Erdos195.RillTip

/-! # The finite threshold test needs comparisons only at selected edges -/

namespace Erdos195.Rill

structure Panel (J : ℕ) (R : RelationZ) (m : ℤ) : Prop where
  rules : Rules R (2*m)
  enter : ∀ {x y : ℤ}, 0 ≤ x → x < m → m ≤ y → y < 2*m → x%2 ≠ y%2 →
    ∀ i : ℕ, i < J → R x (x+1) → R (y-2^(i+1)) y → R x y
  exit : ∀ {x y : ℤ}, 0 ≤ x → x < m → m ≤ y → y < 2*m → x%2 ≠ y%2 →
    ∀ i : ℕ, i < J → R x (x+2^(i+1)) → R (y-1) y → R x y

structure Gain (R : RelationZ) (m : ℤ) (A : ℤ → Prop) : Prop where
  stay : ∀ {x}, A x → 0 ≤ x ∧ x < m
  block : ∀ {x y}, A x → A y → ¬ R x (m+y)

variable {J n : ℕ} {R : RelationZ} {m r : ℤ} {A : ℤ → Prop}

theorem Ladder.near (h : Ladder (Panel J) R n) : Ladder Rules R n := by
  intro i j he a ha hb
  have hh := (h i j he a ha hb).rules.crop (a := 0) (b := 2^j)
    (by decide) (by have : (0:ℤ) < 2^j := by positivity
                    omega)
  rwa [show Sub (Sub R a (2^i)) 0 1 = Sub R a (2^i) by funext x y;simp [Sub]] at hh

theorem Ladder.far (h : Ladder (Panel J) R n) : Ladder Rules (Sub R (2^n) 1) n := by
  intro i j he a ha hb
  have hh := (h i j he a ha hb).rules.crop (a := 2^j) (b := 2^j)
    (by positivity) (by omega)
  have heq : Sub (Sub R (2^n) 1) a (2^i) = Sub (Sub R a (2^i)) (2^j) 1 := by
    funext x y; simp only [Sub,←he,pow_add];ring_nf
  rw [heq];exact hh

theorem Gain.sub {q : ℤ} (h : Gain R (q*m) A) (hr : 0 ≤ r) (hs : r < q) :
    Gain (Sub R r q) m (fun x => A (r+q*x)) where
  stay := by
    intro x hx
    have := h.stay (x := r+q*x) hx
    constructor
    · by_contra! h
      have hh := mul_le_mul_of_nonneg_left (show x ≤ -1 by omega) (by omega : 0 ≤ q)
      rw [mul_neg_one] at hh
      omega
    exact lt_of_mul_lt_mul_left (by omega : q*x < q*m) (by omega)
  block := by
    intro x y hx hy
    unfold Sub
    rw [show r+q*(m+y)=q*m+(r+q*y) by ring]
    exact h.block hx hy

theorem Gain.down (h : Gain R (2*m) A) (hr : Bit r) : Gain (Sub R r 2) m (child A r) := by
  unfold Bit at hr
  unfold child
  simpa only [add_comm r] using h.sub (r := r) (by omega) (by omega)

/-- Gains in both bit classes need a usable edge on at least one side.
Otherwise there would be a phase change on each of the two rows. -/
theorem Gain.trigger (h : Gain R m A) (v : Rules R (2*m))
    (ha : ∃ x, A x ∧ x%2=0) (hb : ∃ y, A y ∧ y%2=1) :
    (∃ x, A x ∧ R x (x+1)) ∨ (∃ y, A y ∧ R (m+y-1) (m+y)) := by
  by_contra! hn
  obtain ⟨x,hx,hx'⟩ := ha
  obtain ⟨y,hy,hy'⟩ := hb
  have ha := h.stay hx
  have hb := h.stay hy
  have run (a b : ℤ) (ha : A a) (hb : A b) (ho : a < b) (he : a%2 ≠ b%2) : False := by
    have h₁ := h.stay ha
    have h₂ := h.stay hb
    have nim (u : ℤ) (hu : A u) : Nimble R (u+1) := by
      unfold Nimble;rw [show u+1-1=u by omega];exact hn.1 u hu
    obtain ⟨i,hi,hi',hj⟩ := v.between (by omega) (by omega) (by omega)
      (nim a ha) (nim b hb) (by omega)
    obtain ⟨k,hk,hk',hl⟩ := v.between (x := m+a) (y := m+b) (by omega) (by omega)
      (by omega) (hn.2 _ ha) (hn.2 _ hb) (by omega)
    exact v.single (by omega) (by omega) (by omega) hj hl
  rcases lt_or_ge x y with hl|hl
  · exact run _ _ hx hy hl (by omega)
  exact run _ _ hy hx (by omega) (by omega)

end Erdos195.Rill

import Erdos195.FC

/-!
# Three successive blocks in a finite arithmetic window

`Frame a b c` ranks the indices of an arithmetic window of length a+b+c.
The three successive spatial blocks each precede the next in rank.
There is no requirement on the order within a block, except for avoidance
of fours in the entire window. Ranks need not fill an interval.
-/

namespace Erdos195.Hinge

def First (a b : ℕ) (i j : ℕ) : Prop :=
  (i < a ∧ a ≤ j) ∨ (i < a+b ∧ a+b ≤ j)

instance (a b i j : ℕ) : Decidable (First a b i j) := by
  unfold First
  infer_instance

structure Frame (a b c : ℕ) where
  p : ℕ → ℤ
  inj : ∀ i j, i < a+b+c → j < a+b+c → p i = p j → i = j
  block : ∀ i j, j < a+b+c → First a b i j → p i < p j
  free : ∀ i j k l, i < a+b+c → l < a+b+c → i+k = j+j → j+l = k+k →
    p i < p j → p j < p k → p k < p l → False

def Fits (a b c : ℕ) : Prop := Nonempty (Frame a b c)

variable {a b c : ℕ}

namespace Frame

variable (f : Frame a b c)

def L (x y : ℕ) : Prop := f.p x ≤ f.p y

theorem rev {x y : ℕ} (h : f.L x y → False) : f.L y x := le_of_not_ge h

theorem cycle (x y z : ℕ) (h : x < a+b+c ∧ y < a+b+c ∧ x ≠ y) :
    f.L x y → f.L y z → f.L z x → False :=
  fun hab hbc hca => h.2.2 (f.inj _ _ h.1 h.2.1 (le_antisymm hab (le_trans hbc hca)))

theorem seam (x y : ℕ) (h : y < a+b+c ∧ First a b x y) : f.L x y :=
  (f.block x y h.1 h.2).le

theorem walk (x y z w : ℕ) (h : x < a+b+c ∧ w < a+b+c ∧ x ≠ y ∧
    x+z = y+y ∧ y+w = z+z) :
    f.L x y → f.L y z → f.L z w → False := by
  intro hxy hyz hzw
  refine f.free x y z w h.1 h.2.1 h.2.2.2.1 h.2.2.2.2
    (lt_of_le_of_ne hxy ?_) (lt_of_le_of_ne hyz ?_) (lt_of_le_of_ne hzw ?_)
  all_goals
    intro he
    have := f.inj _ _ (by omega) (by omega) he
    omega

end Frame

/-- Trim at either *external* end, keeping the middle block untouched. -/
theorem Fits.trim {a' c' : ℕ} (h : Fits a b c) (ha : a' ≤ a) (hc : c' ≤ c) :
    Fits a' b c' := by
  obtain ⟨f⟩ := h
  refine ⟨fun i => f.p (a-a'+i), ?_, ?_, ?_⟩
  · intro i j hi hj he
    exact Nat.add_left_cancel (f.inj _ _ (by omega) (by omega) he)
  · intro i j hj h
    apply f.block _ _ (by omega)
    unfold First at *
    omega
  · intro i j k l hi hl he ht
    exact f.free _ _ _ _ (by omega) (by omega) (by omega) (by omega)

/-- Simultaneous spatial and temporal reversal exchanges the two arms. -/
theorem Fits.flip (h : Fits a b c) : Fits c b a := by
  obtain ⟨f⟩ := h
  let r := fun i => a+b+c-1-i
  refine ⟨fun i => -f.p (r i), ?_, ?_, ?_⟩
  · intro i j hi hj he
    have hh := f.inj (r i) (r j) (by unfold r; omega) (by unfold r; omega) (neg_injective he)
    unfold r at hh
    omega
  · intro i j hj hs
    apply neg_lt_neg
    apply f.block _ _ (by unfold r; omega)
    unfold First at *
    unfold r
    omega
  · intro i j k l hi hl he ht h₁ h₂ h₃
    exact f.free (r l) (r k) (r j) (r i) (by unfold r; omega) (by unfold r; omega)
      (by unfold r; omega) (by unfold r; omega)
      (neg_lt_neg_iff.mp h₃) (neg_lt_neg_iff.mp h₂) (neg_lt_neg_iff.mp h₁)

end Erdos195.Hinge
